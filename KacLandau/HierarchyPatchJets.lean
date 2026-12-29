import KacLandau.HierarchyTestDerivative

/-! # Uniform second derivatives of localized quotients

The density may vanish away from the test. On a neighborhood where
it is below the local lower bound, the numerator vanishes identically.
Thus the convention of division by zero gives the smooth extension.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P D : E → ℝ}
    {A B L : ℝ} {x : E}

omit [NormedSpace ℝ E] in
private theorem quotient_zero (d : Continuous D) (h : ∀ y, P y ≠ 0 → L ≤ D y)
    (z : D x < L) : (P / D) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [d.continuousAt.preimage_mem_nhds (gt_mem_nhds z)] with y hy
  have e : P y = 0 := by_contra fun n => (h y n).not_gt hy
  simp [e]

private theorem quotient_smooth (m : ContDiff ℝ 2 P) (d : ContDiff ℝ 2 D)
    (p : 0 < L) (h : ∀ y, P y ≠ 0 → L ≤ D y) : ContDiff ℝ 2 (P / D) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge (D x) L with z|z
  · exact contDiffAt_const.congr_of_eventuallyEq (quotient_zero d.continuous h z)
  exact m.contDiffAt.div d.contDiffAt (p.trans_le z).ne'

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem quotient_mul (p : 0 < L) (h : ∀ y, P y ≠ 0 → L ≤ D y) (x : E) :
    (P / D) x * D x = P x := by
  by_cases e : P x = 0
  · simp [e]
  exact div_mul_cancel₀ _ (p.trans_le (h x e)).ne'

private theorem abs_product {a b c d : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) :
    |a*b| ≤ c*d := (abs_mul _ _).le.trans
  (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h))

private theorem cancel_lower {y v w : ℝ} (p : 0 < L) (z : L ≤ v) (h : |y*v| ≤ w) :
    |y| ≤ w / L := by
  rw [abs_mul,abs_of_pos (p.trans_le z)] at h
  exact (le_div_iff₀ p).mpr ((mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans h)

def quotientBound (A B L : ℝ) : ℝ :=
  let C := A / L
  let F := (A + C*B) / L
  C + F + (A + C*B + 2*B*F) / L

theorem quotient_jet (m : JetBound P x A) (d : JetBound D x B)
    (p : 0 < L) (h : ∀ y, P y ≠ 0 → L ≤ D y) :
    JetBound (P / D) x (quotientBound A B L) := by
  let U := P / D
  let C := A / L
  let F := (A + C*B) / L
  let H := (A + C*B + 2*B*F) / L
  have ap := m.nn
  have bp := d.nn
  have cp : 0 ≤ C := by unfold C; positivity
  have fp : 0 ≤ F := by unfold F; positivity
  have hp : 0 ≤ H := by unfold H; positivity
  have smooth := quotient_smooth m.smooth d.smooth p h
  change JetBound U x (C + F + H)
  rcases lt_or_ge (D x) L with z|z
  · have e : U =ᶠ[𝓝 x] fun _ => 0 := quotient_zero d.smooth.continuous h z
    have e' : fderiv ℝ U =ᶠ[𝓝 x] fun _ => 0 := by
      have j := e.fderiv (𝕜 := ℝ)
      filter_upwards [j] with y hy
      exact hy.trans (fderiv_const_apply _)
    have v : 0 ≤ C + F + H := by positivity
    refine ⟨smooth,?_,fun u => ?_,fun u w => ?_⟩
    · rw [e.eq_of_nhds,abs_zero]; exact v
    · rw [dir,e'.eq_of_nhds,_root_.zero_apply,abs_zero]; positivity
    rw [dd,e'.fderiv_eq,fderiv_const_apply,_root_.zero_apply,
      _root_.zero_apply,abs_zero]
    positivity
  have e : (fun y => U y * D y) = P := funext (quotient_mul p h)
  have v : |U x| ≤ C := cancel_lower p z (by rw [show U x * D x = P x from congrFun e x]; exact m.val)
  have b (u) : |dir u U x| ≤ F * ‖u‖ := by
    have eq := dir_mul u x (f := U) (smooth.differentiable (by decide))
      (d.smooth.differentiable (by decide))
    rw [e] at eq
    have r : dir u U x * D x = dir u P x - U x * dir u D x := by linarith
    unfold F
    rw [div_mul_eq_mul_div]
    apply cancel_lower p z
    rw [r]
    exact (abs_sub _ _).trans ((add_le_add (m.first u) (abs_product v (d.first u))).trans_eq
      (by ring))
  have c (u w) : |dd u w U x| ≤ H * ‖u‖ * ‖w‖ := by
    have eq := dd_mul u w x (f := U) smooth d.smooth
    rw [e] at eq
    have r : dd u w U x * D x = dd u w P x -
        (U x * dd u w D x + dir w D x * dir u U x + dir w U x * dir u D x) := by linarith
    unfold H
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply cancel_lower p z
    rw [r]
    refine (abs_sub _ _).trans ((add_le_add (m.second u w)
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_product v (d.second u w)) (abs_product (d.first w) (b u))))
        (abs_product (b w) (d.first u))))).trans_eq ?_)
    ring
  refine ⟨smooth,v.trans (by linarith),fun u => (b u).trans ?_,fun u w => (c u w).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)

end KacLandau.Hierarchy.Bridge
end

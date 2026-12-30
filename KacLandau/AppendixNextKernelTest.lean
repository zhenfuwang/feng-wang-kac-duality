import KacLandau.AppendixNextCommute
import KacLandau.EntropyBalanceField

/-! # Testing the angular equation with a translated energy bump -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


def test (m : ℕ) (x y : Config n) := kernel m (x-y)
def trans (m : ℕ) (y x : Config n) := kernel m (x-y)

theorem twice : ContDiff ℝ 2 (kernel m : Config n → ℝ) :=
  (((ballBump m).contDiff.comp energy_smooth).of_le (by norm_cast)).div_const _

theorem test_diff (x : Config n) : ContDiff ℝ 2 (test m x) :=
  (twice m).comp (contDiff_const.sub contDiff_id)

theorem test_compact (x : Config n) : HasCompactSupport (test m x) :=
  (kernel_compact m).comp_homeomorph (Homeomorph.subLeft x)

theorem trans_diff (x : Config n) : ContDiff ℝ 2 (trans m x) :=
  (twice m).comp (contDiff_id.sub contDiff_const)

theorem moll_diff (i : Integrable f) : ContDiff ℝ 2 (mollify m f) :=
  (kernel_compact m).contDiff_convolution_right (mul ℝ ℝ) i.locallyIntegrable (twice m)

theorem tangent_diff (d : ContDiff ℝ 2 f) : ContDiff ℝ 1 (tangent l f) :=
  (d.fderiv_right (m := 1) (by norm_num)).clm_apply (firstV_smooth l)

theorem twice_tangent (d : ContDiff ℝ 2 f) (x : Config n) :
    tangent l (tangent l f) x = curvature l f x := by
  have v := (chain_twice l f x d).second 0
  have u := ((tangent_diff l d).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 (hit_deriv l x 0)
  simpa only [orbit,tangent,hit,collide_zero] using u.unique v

theorem reflect (x y : Config n) :
    curvature l (trans m y) x = angular l (test m x) y := by
  have a := chain_twice l (trans m y) x (trans_diff m y)
  have b := chain_twice l (test m x) y (test_diff m x)
  have j : orbit l (trans m y) x = fun s => orbit l (test m x) y (-s) := by
    funext s
    have q := kernel_hit l m x (hit l (-s) y) s
    have r : hit l s (hit l (-s) y) = y := by
      simpa only [neg_neg,hit] using collide_inv l.1 l.2.1 l.2.2.1 l.2.2.2 (-s) y
    rw [r] at q
    exact q
  have t : orbit l (tangent l (trans m y)) x =
      fun s => -orbit l (tangent l (test m x)) y (-s) := by
    funext s
    have v := a.first s
    rw [j] at v
    exact (v.unique ((b.first (-s)).comp s (hasDerivAt_id' s).neg)).trans
      (by simp)
  have v := a.second 0
  rw [t] at v
  have h := v.unique (((b.second (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).neg)
  rw [angular_eq l _ _ (test_diff m x)]
  simpa [orbit,hit,collide_zero] using h

theorem trans_first (x y : Config n) :
    fderiv ℝ (trans m y) x = fderiv ℝ (kernel m) (x-y) := by
  have d := ((twice m).differentiable (by decide) (x-y)).hasFDerivAt
  exact (d.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).fderiv.trans
    (by ext; simp)

theorem trans_second (x y : Config n) :
    fderiv ℝ (fderiv ℝ (trans m y)) x = fderiv ℝ (fderiv ℝ (kernel m)) (x-y) := by
  rw [show fderiv ℝ (trans m y) = fun z => fderiv ℝ (kernel m) (z-y) from
    funext fun z => trans_first m z y]
  have d := (((twice m).fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero (x-y)).hasFDerivAt
  exact (d.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).fderiv.trans
    (by ext; simp)

theorem trans_cont (x : Config n) : Continuous (fun y => curvature l (trans m y) x) := by
  simp only [curvature,trans_first,trans_second]
  have a := (twice m (n := n)).continuous_fderiv (by decide)
  have b := ((twice m (n := n)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  exact (((b.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).clm_apply
    continuous_const).add ((a.comp (continuous_const.sub continuous_id)).clm_apply continuous_const)

set_option maxHeartbeats 700000 in
theorem trans_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label n) x y,
    |curvature l (trans m y) x| ≤ C * (‖rel l x‖ + ‖rel l x‖ ^ 2) := by
  have d := twice m (n := n)
  have k := kernel_compact m (n := n)
  obtain ⟨A,hA,a⟩ := compact_scale_bound (d.continuous_fderiv (by decide)) (k.fderiv ℝ) 0
  obtain ⟨B,_,b⟩ := compact_scale_bound
    ((d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide))
    ((k.fderiv ℝ).fderiv ℝ) 0
  refine ⟨max A B,hA.trans (le_max_left _ _),fun l x y =>
    curvature_bound l (trans m y) x ?_ ?_⟩
  · rw [trans_first]
    simpa only [pow_zero,div_one] using (a (x-y)).trans
      (div_le_div_of_nonneg_right (le_max_left A B) (pow_nonneg (scale_pos _).le 0))
  rw [trans_second]
  simpa only [pow_zero,div_one] using (b (x-y)).trans
    (div_le_div_of_nonneg_right (le_max_right A B) (pow_nonneg (scale_pos _).le 0))



theorem trans_int (i : Integrable f) (x : Config n) :
    Integrable (fun y => f y * curvature l (trans m y) x) := by
  obtain ⟨C,_,b⟩ := trans_bound m n
  exact i.mul_bdd (trans_cont l m x).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [norm_eq_abs]; exact b l x y)

theorem curvature_repr (i : Integrable f) (x : Config n) :
    curvature l (mollify m f) x = ∫ y, f y * curvature l (trans m y) x := by
  obtain ⟨C,_,b⟩ := trans_bound m n
  let A (s : ℝ) (y : Config n) := f y * tangent l (trans m y) (hit l s x)
  let B (s : ℝ) (y : Config n) := f y * curvature l (trans m y) (hit l s x)
  have a (s) : Integrable (A s) := by
    simp only [A,tangent,trans_first]
    exact tangent_int l m i _
  have z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := B)
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun s => (a s).1) (a 0) (trans_int l m i _).1
    (ae_of_all _ fun y s _ => by
      unfold B
      rw [norm_mul,norm_eq_abs,norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa only [norm_rel_hit] using b l (hit l s x) y)
        (abs_nonneg _))
    (i.abs.mul_const (C * (‖rel l x‖ + ‖rel l x‖^2))) (ae_of_all _ fun y s _ =>
      ((chain_twice l (trans m y) x (trans_diff m y)).second s).const_mul (f y))).2
  have e : (fun s => ∫ y, A s y) = orbit l (tangent l (mollify m f)) x := by
    funext s
    rw [orbit,tangent_repr l m i]
    simp only [A,tangent,trans_first]
  rw [e] at z
  simpa only [B,orbit,hit,collide_zero] using
    ((chain_twice l _ x (moll_diff m i)).second 0).unique z

end KacLandau.Barrier.Entropy.Root.Uniqueness
end

import KacLandau.HierarchyPositiveSpace

/-! # Uniform constants on a compact cylinder at positive times -/

noncomputable section
open MeasureTheory Finset Set Metric Filter
open scoped Topology
namespace KacLandau.Expansion

variable {γ M T t : ℝ} {f : Curve} {a : ScalarField}

theorem lower {P : PDF Velocity} (h : Spatial γ P.val) {R c : ℝ} {z x : Velocity}
    (p : 0 ≤ c)
    (m : ∀ᶠ y in 𝓝 x, c * cap R z y ^ 2 - P y ≤ c * cap R z x ^ 2 - P x) :
    c * (8 * form (aBar γ P.val x) (x-z).ofLp (x-z).ofLp -
      4 * cap R z x * ∑ i, aBar γ P.val x i i) ≤
        contract (aBar γ P.val x) (hess P.val x) := by
  let H : Mat := fun i j => hess P.val x i j - c * curvature (cap R z x) (x-z) i j
  have e (A : Mat) : contract A H = contract A (hess P.val x) -
      c * contract A (curvature (cap R z x) (x-z)) := by
    simp only [H,contract,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have w (v : Velocity) : 0 ≤ form H v.ofLp v.ofLp := by
    have s (A : Mat) : form A v.ofLp v.ofLp = contract (outer v.ofLp v.ofLp) A := by
      unfold form contract
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
    have b := compare h.smooth p m v
    rw [s,s] at b
    rw [s,e]
    exact sub_nonneg.mpr b
  have r := positive_pair w h x
  rw [e] at r
  refine le_trans (le_of_eq ?_) (sub_nonneg.mp r)
  congr 1
  simp only [contract,form,outer,curvature,mul_sub,sum_sub_distrib,mul_ite,mul_zero,
    sum_ite_eq,Finset.mem_univ,ite_true,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => mul_comm _ _

theorem uniform (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (T : ℝ) (z : Velocity) {R : ℝ} (rp : 0 ≤ R) :
    ∃ κ B : ℝ, 0 < κ ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ closedBall z R,
      (∀ v : Velocity, κ * kinetic v ≤ form (aBar γ (f t).val x) v.ofLp v.ofLp) ∧
      (∑ i, aBar γ (f t).val x i i) ≤ 3*B ∧ cBar γ (f t).val x ≤ B := by
  obtain ⟨U,V,H⟩ := (h.reference mom).horizon mom T
  have k := isCompact_closedBall z R
  have ne : (closedBall z R).Nonempty := ⟨z,mem_closedBall_self rp⟩
  obtain ⟨u,_,b⟩ := k.exists_isMinOn ne (br_cont γ).continuousOn
  let g := fun x => budget U V * (br (γ+2) x + br (driftOrder γ) x)
  obtain ⟨w,_,c⟩ := k.exists_isMaxOn ne (show Continuous g by unfold g; fun_prop).continuousOn
  refine ⟨coercivity γ M * br γ u,g w,mul_pos (coercivity_pos _ h.one) (br_pos _ _),
    fun t ht x hx => ?_⟩
  have s := H.slice (show t ∈ Icc 0 T from Ioc_subset_Icc_self ht)
  have p := H.ref.toRegular.profile ht.1
  have j : budget U V * (br (γ+2) x + br (driftOrder γ) x) ≤ g w := c hx
  rw [mul_add] at j
  refine ⟨fun v => ?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b hx)
      (coercivity_pos γ h.one).le) (kinetic_nn v)).trans
        (elliptic_vel x (h.spatial ht.1) (h.normal _ ht.1.le) h.one (h.cap_all _ ht.1.le) v)
  · have d (i : Axis) := ((le_abs_self _).trans (s.A_le p x i i)).trans
      ((le_add_of_nonneg_right (mul_nonneg s.budget_pos.le
        (br_pos (driftOrder γ) x).le)).trans j)
    simpa [Axis] using sum_le_sum (s := Finset.univ) (fun i _ => d i)
  · exact ((le_abs_self _).trans (s.C_le p x)).trans
      ((le_add_of_nonneg_left (mul_nonneg s.budget_pos.le (br_pos _ _).le)).trans j)

theorem strict {κ r : ℝ} (p : 0 < κ) (u : 0 < r) (b B : ℝ) :
    ∃ L : ℝ, ∀ q d : ℝ, r ≤ q+d →
      2*b*q - L*q^2 + B*q^2 < 8*κ*d - 4*q*(3*B) := by
  let a := 2*b + 12*B + 8*κ
  have k := mul_pos p u
  refine ⟨B + a^2/(4*κ*r),fun q d h => ?_⟩
  have v : a*q < a^2/(4*κ*r)*q^2 + 8*κ*r := by
    rw [div_mul_eq_mul_div,← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (a*q - 2*κ*r),sq_pos_of_pos k]
  unfold a at v
  linarith only [v,mul_le_mul_of_nonneg_left h p.le]

end KacLandau.Expansion
end

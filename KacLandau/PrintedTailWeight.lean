import KacLandau.PrintedTailVolume
import KacLandau.PrintedDataBounds

/-! # The radial weight in cutoff coordinates -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed.Tail

variable {b ε : ℝ}

def S (b ε : ℝ) (x : Velocity) := step b (ε^2 * ‖x‖)
def G (ε : ℝ) (x : Velocity) := Real.exp (-(ε^2 * kinetic x))

theorem S_smooth (b ε : ℝ) : ContDiff ℝ ∞ (S b ε) :=
  radial_smooth (step_smooth b) (step_zero b) _

theorem G_smooth (ε : ℝ) : ContDiff ℝ ∞ (G ε) :=
  (contDiff_const.mul (contDiff_id.norm_sq ℝ)).neg.exp

theorem V_smooth (b ε : ℝ) : ContDiff ℝ ∞ (V b ε) :=
  (contDiff_const.sub (S_smooth b ε)).add ((S_smooth b ε).mul (G_smooth ε))

theorem G_pos (ε : ℝ) (x : Velocity) : 0 < G ε x := Real.exp_pos _
theorem G_le (ε : ℝ) (x : Velocity) : G ε x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg ε) (kinetic_nn x)))

theorem V_range (h : b ∈ Ioc (0:ℝ) 1) (ε : ℝ) (x : Velocity) :
    0 < V b ε x ∧ V b ε x ≤ 1 :=
  let u := blend (step_truncation h) (ε^2 * ‖x‖) _ (G_le ε x)
  ⟨(G_pos ε x).trans_le u.1,u.2⟩

theorem V_inside {x : Velocity} (a : ε^2 * ‖x‖ ≤ 1) :
    V b ε x = 1 := by simp [V,step_zero _ _ a]

theorem V_flat (h : b ∈ Ioc (0:ℝ) 1) {x : Velocity} (a : ε^2 * ‖x‖ ≤ 1) (i : Axis) :
    dx i (V b ε) x = 0 := by
  have m : IsLocalMax (V b ε) x :=
    Eventually.of_forall (fun y => (V_range h ε y).2.trans_eq (V_inside a).symm)
  rw [dx,dir,m.fderiv_eq_zero]
  rfl

theorem scale_norm (ε : ℝ) (x : Velocity) : ‖ε^2 • x‖ = ε^2 * ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]

theorem scale_square (u : ε ≤ 1) (p : 0 < ε) (x : Velocity) :
    kinetic (ε^2 • x) ≤ ε^2 * kinetic x := by
  unfold kinetic
  rw [scale_norm,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (sq_nonneg ε) (pow_le_one₀ p.le u) (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

theorem V_le (h : b ∈ Ioc (0:ℝ) 1) (u : ε ≤ 1) (p : 0 < ε) (x : Velocity) :
    V b ε x ≤ envelope b (ε^2 • x) := by
  rcases lt_or_ge (ε^2 * ‖x‖) 3 with t|t
  · have w : ‖ε^2 • x‖ < 3 := by rwa [scale_norm]
    exact (V_range h ε x).2.trans ((disk_in w).symm.le.trans
      ((layer_bulk b _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)))
  rw [V, step_far h _ (by linarith : 2 ≤ ε^2 * ‖x‖), sub_self,zero_add,one_mul]
  apply le_add_of_nonneg_of_le (layer_nn _ _)
  apply Real.exp_le_exp.mpr
  change -(ε^2 * kinetic x) ≤ _
  linarith [scale_square u p x,kinetic_nn (ε^2 • x)]

theorem S_partial (b ε : ℝ) (i : Axis) {x : Velocity} (z : x ≠ 0) :
    (dx i (S b ε) x)^2 ≤ (deriv (step b) ‖ε^2 • x‖)^2 * ε^4 := by
  have f : DifferentiableAt ℝ norm x := differentiableAt_id.norm ℝ z
  have d := ((step_smooth b).differentiable (by simp) (ε^2*‖x‖)).hasDerivAt
  have a : dx i (S b ε) x = deriv (step b) (ε^2 * ‖x‖) *
      (ε^2 * (fderiv ℝ norm x (basis i))) := by
    have g := d.comp_hasFDerivAt x (f.hasFDerivAt.const_smul (ε^2))
    change HasFDerivAt (S b ε) _ x at g
    simp only [dx,dir,g.fderiv,_root_.smul_apply,smul_eq_mul]
  have k : ‖fderiv ℝ norm x (basis i)‖ ≤ 1 := by
    refine ((fderiv ℝ norm x).le_opNorm _).trans ?_
    rw [norm_basis,mul_one]
    have L : LipschitzWith 1 (norm : Velocity → ℝ) := lipschitzWith_one_norm
    exact norm_fderiv_le_of_lipschitz ℝ L
  have j : (fderiv ℝ norm x (basis i))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [a,mul_pow,mul_pow,scale_norm,← pow_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (show 0 ≤ ε^4 by positivity) j) (sq_nonneg _)

theorem G_partial (ε : ℝ) (i : Axis) (x : Velocity) :
    dx i (G ε) x = G ε x * (-(ε^2 * (2 * x i))) := by
  have f : Differentiable ℝ kinetic := differentiable_id.norm_sq ℝ
  have d := ((f x).hasFDerivAt.const_smul (ε^2)).neg.exp
  change HasFDerivAt (G ε) _ x at d
  rw [← dx_kinetic i x]
  simp only [dx,dir,d.fderiv,_root_.smul_apply,smul_eq_mul,_root_.neg_apply]
  rfl

/-- On the active region the Gaussian derivative has a uniform
majorant in the outer coordinate. -/
theorem G_bound (b : ℝ) (u : ε ≤ 1) (p : 0 < ε) (i : Axis) {x : Velocity}
    (a : 1 < ε^2 * ‖x‖) :
    (dx i (G ε) x)^2 ≤ 32 * ε^4 * envelope b (ε^2 • x) * G ε x := by
  let z := ε^2 * kinetic x
  have n : 0 ≤ z := mul_nonneg (sq_nonneg ε) (kinetic_nn _)
  have y : ‖x‖ ≤ z := by
    unfold z kinetic
    rw [sq ‖x‖,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) a.le
  have k : (x i)^2 ≤ z^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ((axis_bound x i).trans y) 2
  have e := Real.pow_div_factorial_le_exp (z/2) (by positivity) 2
  have j : (x i)^2 ≤ 8 * Real.exp (z/2) := by
    norm_num [Nat.factorial] at e
    linarith
  have m : (x i)^2 * G ε x ≤ 8 * envelope b (ε^2 • x) := by
    refine (mul_le_mul_of_nonneg_right j (G_pos _ _).le).trans ?_
    rw [mul_assoc,G,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply le_add_of_nonneg_of_le (layer_nn _ _)
    apply Real.exp_le_exp.mpr
    unfold z
    linarith [scale_square u p x]
  rw [G_partial]
  calc
    _ = 4 * ε^4 * ((x i)^2 * G ε x) * G ε x := by ring
    _ ≤ 4 * ε^4 * (8 * envelope b (ε^2 • x)) * G ε x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (by positivity)) (G_pos _ _).le
    _ = _ := by ring

theorem V_partial (b ε : ℝ) (i : Axis) (x : Velocity) :
    dx i (V b ε) x =
      (G ε x - 1) * dx i (S b ε) x + S b ε x * dx i (G ε) x := by
  have s := (S_smooth b ε).differentiable (by simp)
  have g := (G_smooth ε).differentiable (by simp)
  change dx i (fun y => 1 - S b ε y + S b ε y * G ε y) x = _
  rw [dx_add _ _ (f := fun y => 1 - S b ε y) (g := fun y => S b ε y * G ε y)
    ((differentiable_const _).sub s) (s.mul g),
    dx_sub _ _ (differentiable_const _) s,dx_const,dx_mul _ _ s g]
  ring

end KacLandau.Appendix.Printed.Tail
end

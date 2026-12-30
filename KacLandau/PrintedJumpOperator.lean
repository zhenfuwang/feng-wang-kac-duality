import KacLandau.PrintedJumpProfile
import KacLandau.HardAngular

/-! # An exact angular outerPrimitive on the first plateau -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard
variable {κ : ℝ → ℝ} {b : ℝ}

theorem op_quad (d : ContDiff ℝ ∞ κ) {B : ℝ → ℝ} (v : ContDiff ℝ ∞ B)
    (b : ℝ) (x : Config 2) :
    op b (quad κ B) x = step b ‖z x‖ * (‖z x‖ ^ (-3 : ℝ) * (-12 * quad κ B x)) +
      (b^6)^2 * laplacian (quad κ B) x := by
  let a := step b ‖z x‖ / cutoffProfile ‖z x‖
  have c (i j : Fin 2) : step b (‖x i - x j‖/1) = a * cutoffProfile (‖x i - x j‖/1) := by
    have w : step b ‖z x‖ = a * cutoffProfile ‖z x‖ := by
      rcases le_or_gt ‖z x‖ 1 with h|h
      · rw [step_zero _ _ h,profile_zero _ h,mul_zero]
      have k : 0 < cutoffProfile ‖z x‖ := Real.smoothTransition.pos_of_pos (sub_pos.mpr h)
      exact (div_mul_cancel₀ _ k.ne').symm
    by_cases eq : i = j
    · simp [eq,step_zero _ _ zero_le_one,profile_zero _ zero_le_one]
    rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [div_one]; exact w
    rw [div_one,norm_sub_rev]; exact w
  have e (φ : Config 2 → ℝ) :
      op b φ x = a * L0 φ x + (b^6)^2 * laplacian φ x := by
    simp only [op,L0,regularized,c,one_mul,add_sub_cancel_right,mul_assoc,← Finset.mul_sum]
    ring
  rw [e,L0_quad d v,← mul_assoc]
  have y := c 0 1
  rw [div_one] at y
  rw [show a * cutoffProfile ‖z x‖ = step b ‖z x‖ from y.symm]

def inverseMode (r : ℝ) := -((Real.sqrt r)^3 * cutoffProfile (2*r))/12

theorem inverseMode_smooth : ContDiff ℝ ∞ inverseMode := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases le_or_gt r 0 with u|u
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show r < 1/2 by linarith)] with a ha
    simp [inverseMode,profile_zero (2*a) (by linarith [show a < 1/2 from ha])]
  have sq : ContDiffAt ℝ ∞ Real.sqrt r := (contDiffAt_id (x := r)).sqrt u.ne'
  have t : ContDiff ℝ ∞ (fun z => cutoffProfile (2*z)) := by have := profile_smooth; fun_prop
  exact ((sq.pow 3).mul t.contDiffAt).neg.div_const _

def inside (κ : ℝ → ℝ) (h : ℝ) := quad κ (innerRamp h)

def outside (κ : ℝ → ℝ) (h : ℝ) := quad κ (outerRamp h)

def outerPrimitive (κ : ℝ → ℝ) (h : ℝ) := quad κ (fun r => inverseMode r * outerRamp h r)

theorem op_inside (d : ContDiff ℝ ∞ κ) (b : ℝ) (x : Config 2) :
    op b (inside κ (b^2)) x = (b^6)^2 * laplacian (inside κ (b^2)) x := by
  unfold inside
  rw [op_quad d (inner_smooth _)]
  rcases le_or_gt ‖z x‖ 1 with h|h
  · rw [step_zero _ _ h,zero_mul,zero_add]
  have r : 1 < s x := by unfold s; nlinarith
  by_cases e : b = 0
  · simp [quad,innerRamp,e]
  simp only [quad,inner_vanish (sq_pos_of_ne_zero e) _ r,mul_zero,zero_mul,zero_add]

theorem outerPrimitive_smooth (d : ContDiff ℝ ∞ κ) (h : ℝ) : ContDiff ℝ ∞ (outerPrimitive κ h) :=
  quad_smooth d (inverseMode_smooth.mul (outer_smooth h))

theorem op_outerPrimitive (d : ContDiff ℝ ∞ κ) (p : 0 < b) (q : b^2 ≤ 1/8) (x : Config 2) :
    op b (outerPrimitive κ (b^2)) x =
      b * outside κ (b^2) x + (b^6)^2 * laplacian (outerPrimitive κ (b^2)) x := by
  unfold outerPrimitive outside
  rw [op_quad d (inverseMode_smooth.mul (outer_smooth _))]
  congr 1
  by_cases e : outerRamp (b^2) (s x) = 0
  · simp [quad,e]
  have u : 1+b^2/2 < s x := lt_of_not_ge fun h => e (outer_vanish (pow_pos p 2) _ h)
  have v : s x ≤ 1+2*b^2 := by
    by_contra! h
    have w : 2 < (s x-1)/b^2 := (lt_div_iff₀ (pow_pos p 2)).mpr (by linarith)
    exact e (by simp [outerRamp,profile_deriv_gt w])
  have l : 1+b^2/8 ≤ ‖z x‖ := by
    unfold s at u
    nlinarith [norm_nonneg (z x),mul_nonneg (sq_nonneg b) (sub_nonneg.mpr q)]
  have r : ‖z x‖ ≤ 3/2 := by unfold s at v; nlinarith
  have nz : 0 < ‖z x‖ := by linarith [sq_nonneg b]
  have y : cutoffProfile (2*s x) = 1 := profile_truncation.far _ (by linarith [sq_nonneg b])
  rw [step_middle p l r,quad,quad,inverseMode,y,
    show Real.sqrt (s x) = ‖z x‖ from Real.sqrt_sq (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _),show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

end KacLandau.Appendix.Printed
end

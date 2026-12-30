import KacLandau.HardRamp
import KacLandau.ParabolicWalk

/-! # An admissible hard cutoff with a low first step

The width of the first transition is proportional to the square of its
height. The second transition has fixed width, with square vanishing of
the complementary profile.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard

def ramp (r : ℝ) := 1 - (1 - Real.smoothTransition r)^2

def step (b r : ℝ) := b * ramp (8 * (r-1) / b^2) + (1-b) * ramp (2*r-3)

def op (b : ℝ) : Generator (Config 2) :=
  fun φ x => regularized (-3) 1 (step b) 2 φ x - laplacian φ x + (b^6)^2 * laplacian φ x

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by unfold ramp; fun_prop

theorem ramp_unit (r : ℝ) : ramp r ∈ Icc (0:ℝ) 1 := by
  unfold ramp
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _))),sub_le_self _ (sq_nonneg _)⟩

theorem ramp_zero {r : ℝ} (h : r ≤ 0) : ramp r = 0 := by
  simp [ramp,Real.smoothTransition.zero_of_nonpos h]

theorem ramp_one {r : ℝ} (h : 1 ≤ r) : ramp r = 1 := by
  simp [ramp,Real.smoothTransition.one_of_one_le h]

theorem step_smooth (b : ℝ) : ContDiff ℝ ∞ (step b) := by unfold step ramp; fun_prop

theorem step_zero (b r : ℝ) (h : r ≤ 1) : step b r = 0 := by
  rw [step,ramp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)),
    ramp_zero (by linarith),mul_zero,mul_zero,zero_add]

variable {b : ℝ}

theorem step_unit (h : b ∈ Ioc (0:ℝ) 1) (r : ℝ) : step b r ∈ Icc (0:ℝ) 1 := by
  unfold step
  have i := sub_nonneg.mpr h.2
  exact ⟨add_nonneg (mul_nonneg h.1.le (ramp_unit _).1) (mul_nonneg i (ramp_unit _).1),
    (add_le_add (mul_le_of_le_one_right h.1.le (ramp_unit _).2)
      (mul_le_of_le_one_right i (ramp_unit _).2)).trans_eq (by ring)⟩

theorem step_far (h : b ∈ Ioc (0:ℝ) 1) (r : ℝ) (hr : 2 ≤ r) : step b r = 1 := by
  have z := pow_le_one₀ h.1.le h.2 (n := 2)
  rw [step,ramp_one ((one_le_div (pow_pos h.1 2)).mpr (by linarith)),
    ramp_one (by linarith)]
  ring

theorem step_middle (h : 0 < b) {r : ℝ} (s : 1 + b^2/8 ≤ r) (t : r ≤ 3/2) :
    step b r = b := by
  rw [step,ramp_one ((one_le_div (pow_pos h 2)).mpr (by linarith)),
    ramp_zero (by linarith)]
  ring

theorem step_truncation (h : b ∈ Ioc (0:ℝ) 1) : Truncation (step b) :=
  ⟨(step_smooth b).continuous.measurable,step_unit h,step_far h⟩

def step_profile (h : b ∈ Ioc (0:ℝ) 1) : ViscousWalk.Profile (step b) :=
  step_truncation h

end KacLandau.Appendix.Printed
end

import KacLandau.AppendixInitialLimit

/-! # Smooth inner and outer ramps at the cutoff sphere -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open Appendix

theorem profile_deriv_nonneg (r : ℝ) : 0 ≤ deriv cutoffProfile r :=
  (show Monotone cutoffProfile from fun _ _ h =>
    Real.smoothTransition.monotone (sub_le_sub h le_rfl)).deriv_nonneg

theorem profile_deriv_lt {r : ℝ} (q : r < 1) : deriv cutoffProfile r = 0 := by
  have e : cutoffProfile =ᶠ[𝓝 r] fun _ => 0 :=
    (gt_mem_nhds q).mono fun t ht => profile_zero t (le_of_lt ht)
  rw [e.deriv_eq,deriv_const]

theorem profile_deriv_gt {r : ℝ} (q : 2 < r) : deriv cutoffProfile r = 0 := by
  have e : cutoffProfile =ᶠ[𝓝 r] fun _ => 1 :=
    (lt_mem_nhds q).mono fun t ht => profile_truncation.far t (le_of_lt ht)
  rw [e.deriv_eq,deriv_const]

def strip (h r : ℝ) := cutoffProfile ((r-1)/h + 3) - cutoffProfile ((r-1)/h)
def innerRamp (h r : ℝ) := 2 * r * (deriv cutoffProfile ((r-1)/h + 3) / h)
def outerRamp (h r : ℝ) := 2 * r * (deriv cutoffProfile ((r-1)/h) / h)

theorem strip_smooth (h : ℝ) : ContDiff ℝ ∞ (strip h) := by
  unfold strip
  have := profile_smooth
  fun_prop

theorem profile_deriv_smooth : ContDiff ℝ ∞ (deriv cutoffProfile) :=
  ((contDiff_succ_iff_deriv (n := ∞)).mp (by simpa using profile_smooth)).2.2

theorem inner_smooth (h : ℝ) : ContDiff ℝ ∞ (innerRamp h) := by
  unfold innerRamp
  have := profile_deriv_smooth
  fun_prop

theorem outer_smooth (h : ℝ) : ContDiff ℝ ∞ (outerRamp h) := by
  unfold outerRamp
  have := profile_deriv_smooth
  fun_prop

variable {h r : ℝ}

theorem inner_vanish (p : 0 < h) (r : ℝ) (q : 1 < r) : innerRamp h r = 0 := by
  have u := div_pos (sub_pos.mpr q) p
  simp [innerRamp,profile_deriv_gt (show 2 < (r-1)/h + 3 by linarith)]

theorem outer_vanish (p : 0 < h) (r : ℝ) (q : r ≤ 1 + h/2) : outerRamp h r = 0 := by
  have u : (r-1)/h < 1 := (div_lt_iff₀ p).mpr (by linarith)
  simp [outerRamp,profile_deriv_lt u]

theorem strip_bound (h r : ℝ) : |strip h r| ≤ 1 := by
  have a := profile_truncation.unit ((r-1)/h + 3)
  have b := profile_truncation.unit ((r-1)/h)
  unfold strip
  exact abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩

theorem strip_away (q : r ≠ 1) : ∀ᶠ h in 𝓝[>] (0:ℝ), strip h r = 0 := by
  rcases lt_or_gt_of_ne q with l | l
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < (1-r)/2 by linarith))] with h (p : 0 < h) (u : h < (1-r)/2)
    have a : (r-1)/h < -2 := (div_lt_iff₀ p).mpr (by linarith)
    rw [strip,profile_zero _ (by linarith),profile_zero _ (by linarith),sub_self]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < (r-1)/2 by linarith))] with h (p : 0 < h) (u : h < (r-1)/2)
    have a : 2 < (r-1)/h := (lt_div_iff₀ p).mpr (by linarith)
    rw [strip,profile_truncation.far _ (by linarith),profile_truncation.far _ a.le,sub_self]

theorem strip_deriv (h r : ℝ) :
    deriv (strip h) r * (2*r) = innerRamp h r - outerRamp h r := by
  have a := (hasDerivAt_id' r |>.sub_const 1).div_const h
  have d := profile_smooth.differentiable (by simp)
  have e := ((d _).hasDerivAt.comp r (a.add_const 3)).sub ((d _).hasDerivAt.comp r a)
  rw [show deriv (strip h) r = _ from e.deriv]
  simp only [innerRamp,outerRamp]
  ring

end KacLandau.Hard
end

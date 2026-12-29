import KacLandau.PairGap

/-! # Splitting the square of the drift at unit relative speed -/

noncomputable section
open Metric Set
namespace KacLandau

def pairPower (γ : ℝ) (z : Velocity) := ‖z‖ ^ (2*γ+4)

@[fun_prop] theorem pairPower_meas (γ) : Measurable (pairPower γ) :=
  measurable_id.norm.pow_const _

theorem pairPower_nn (γ z) : 0 ≤ pairPower γ z := Real.rpow_nonneg (norm_nonneg _) _

theorem pairPower_neg (γ z) : pairPower γ (-z) = pairPower γ z := by simp [pairPower]

theorem diffusion_sq (γ z i j) : diffusion γ z i j ^ 2 ≤ 4 * pairPower γ z := by
  by_cases a : z = 0
  · subst z; simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pairPower_nn γ 0)
  refine (sq_of_abs (diffusion_le γ z i j)).trans_eq ?_
  rw [mul_pow,← Real.rpow_add_natCast (norm_ne_zero_iff.mpr a),← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num [pairPower,show (γ+2)*2=2*γ+4 by ring]

theorem drift_sq {γ : ℝ} (l : -3 ≤ γ) (z i) :
    drift γ z i ^ 2 ≤ 4 * (pairPower γ z + localPow (-4) z) := by
  by_cases a : z = 0
  · subst z
    rw [drift_zero]
    norm_num
    exact add_nonneg (pairPower_nn _ _) (localPow_nn _ _)
  refine (sq_of_abs (drift_le γ z i)).trans ?_
  have p := norm_pos_iff.mpr a
  rw [mul_pow,← Real.rpow_add_one p.ne',← Real.rpow_mul_natCast p.le,
    show (2:ℝ)^2=4 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)
  push_cast
  rcases lt_or_ge ‖z‖ 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (pairPower_nn _ _))
    rw [localPow,indicator_of_mem (mem_ball_zero_iff.mpr h)]
    exact Real.rpow_le_rpow_of_exponent_ge p h.le (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le h (show (γ+1)*2 ≤ 2*γ+4 by linarith)).trans
    (le_add_of_nonneg_right (localPow_nn _ _))

theorem localPower_cancel (z) : localPow (-4) z * ‖z‖^2 = singular z := by
  by_cases p : z = 0
  · subst z; simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,singular_zero]
  by_cases h : z ∈ ball (0 : Velocity) 1
  · rw [localPow,indicator_of_mem h,singular_value (mem_ball_zero_iff.mp h),
      ← Real.rpow_add_natCast (norm_ne_zero_iff.mpr p)]
    norm_num
  simp only [singular,localPow,indicator_of_notMem h,zero_mul]

end KacLandau
end

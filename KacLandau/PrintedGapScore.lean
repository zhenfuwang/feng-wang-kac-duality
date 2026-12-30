import KacLandau.PrintedGapMask

/-! # The core score is supported in a fixed ball -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed.Gap

open MaxwellMolecules JointFisher

open Metric

def scoreCap (A D : ℝ) := (A+D) * A^2 * volume.real (closedBall (0:Velocity) A)

variable {ρ ε A D : ℝ} {p q R : Velocity → ℝ}

theorem scoreCap_nn (a : 1 ≤ A) (d : 0 < D) : 0 ≤ scoreCap A D :=
  mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) measureReal_nonneg

theorem score_budget (a : 1 ≤ A) (d : 0 < D)
    (r : 0 < ρ) (e : ε ∈ Ioc (0:ℝ) 1) (s : Packet ρ ε A p q)
    (j : Continuous R) (n : ∀ x, 0 < R x) (u : ∀ x, R x ≤ p x + D*ε^4) (i : Axis) :
    let V := fun x => R x * score p ε i x ^ 2
    Integrable V ∧ (∫ y, V y) ≤ scoreCap A D / ρ^2 := by
  intro V
  have o (x) (z : x ∉ closedBall (0:Velocity) A) : V x = 0 := by
    rw [mem_closedBall_zero_iff] at z
    simp [V,s.score_away i (not_le.mp z)]
  have c : Continuous V := j.mul ((s.score_smooth e.1 i).continuous.pow 2)
  have k := isCompact_closedBall (0:Velocity) A
  have l (x) : |score p ε i x| ≤ A/ρ := by
    have y := add_pos_of_nonneg_of_pos (s.pos x) (pow_pos e.1 4)
    rw [score,abs_div,abs_of_pos y,div_le_div_iff₀ y r,mul_comm]
    exact s.d1 i x
  have b (x) : R x ≤ A+D :=
    (u x).trans (add_le_add (s.cap x) (mul_le_of_le_one_right d.le (pow_le_one₀ e.1.le e.2)))
  refine ⟨c.integrable_of_hasCompactSupport (HasCompactSupport.intro k o),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero o]
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (f := V) (μ := volume) (C := (A+D) * (A/ρ)^2) k.measure_lt_top (fun x _ => ?_)).trans_eq ?_)
  · unfold V
    rw [Real.norm_of_nonneg (mul_nonneg (n x).le (sq_nonneg _))]
    exact mul_le_mul (b x)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (l x) 2)
      (sq_nonneg _) (by linarith)
  · rw [scoreCap,div_pow]
    ring

end KacLandau.Appendix.Printed.Gap
end

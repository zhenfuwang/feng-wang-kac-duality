import KacLandau.PrintedTailWeight

/-! # A pointwise majorant for the weighted square of the cutoff gradient -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed.Tail

theorem sq_sum (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem slope :
    ∃ L : ℝ, 0 < L ∧ ∀ {b ε : ℝ}, b ∈ Ioc (0:ℝ) (1/2) → 0 < ε → ε ≤ 1 →
      ∀ i x, (dx i (V b ε) x)^2 ≤ L * ε^4 * envelope b (ε^2 • x) * V b ε x := by
  obtain ⟨K,k,h⟩ := step_control
  refine ⟨2*K+64,by positivity,?_⟩
  intro b ε hb p u i x
  have q : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have e := envelope_nn b (ε^2 • x)
  have v := (V_range q ε x).1
  by_cases a : ε^2 * ‖x‖ ≤ 1
  · rw [V_flat q a,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have t := not_le.mp a
  have z : x ≠ 0 := by intro r; simp [r] at a
  have s : S b ε x ∈ Icc 0 1 := step_unit q _
  have g := G_pos ε x
  have y : 1-S b ε x ≤ V b ε x := le_add_of_nonneg_right (mul_nonneg s.1 g.le)
  have f : G ε x ≤ V b ε x :=
    (blend (step_truncation q) (ε^2*‖x‖) _ (G_le ε x)).1
  have w : ((G ε x - 1) * dx i (S b ε) x)^2 ≤ K * ε^4 * envelope b (ε^2 • x) * V b ε x := by
    rw [mul_pow]
    have r : (G ε x - 1)^2 ≤ 1 := by nlinarith [G_le ε x]
    refine (mul_le_of_le_one_left (sq_nonneg _) r).trans ((S_partial b ε i z).trans ?_)
    rw [scale_norm]
    have j := h b hb (ε^2 • x)
    rw [scale_norm] at j
    have l : layer b (ε^2 • x) ≤ envelope b (ε^2 • x) :=
      le_add_of_nonneg_right (Real.exp_pos _).le
    have n := j.trans (mul_le_mul (mul_le_mul_of_nonneg_left l k.le) y
      (sub_nonneg.mpr s.2) (mul_nonneg k.le e))
    exact (mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ ε^4)).trans_eq (by ring)
  have j : (S b ε x * dx i (G ε) x)^2 ≤ 32 * ε^4 * envelope b (ε^2 • x) * V b ε x := by
    rw [mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ s.1 s.2)).trans ?_
    exact (G_bound b u p i t).trans (mul_le_mul_of_nonneg_left f (by positivity))
  rw [V_partial]
  refine (sq_sum _ _).trans ?_
  linarith only [w,j]

end KacLandau.Appendix.Printed.Tail
end

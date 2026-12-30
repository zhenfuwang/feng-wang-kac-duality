import KacLandau.PrintedTailSlope

/-!
# Comparison with the logarithmic derivative of the compact component

The correction to the score is estimated separately from the derivative
of the radial weight. Where that derivative may be nonzero, the compact
component vanishes identically.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed.Tail

variable {A ε ρ b L : ℝ} {p q : Velocity → ℝ}

def core (ε : ℝ) (p q : Velocity → ℝ) (x : Velocity) := p x + q x + ε^4

theorem core_smooth (ε : ℝ) (d : ContDiff ℝ ∞ p) (f : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (core ε p q) := (d.add f).add contDiff_const

theorem core_dx (ε : ℝ) (d : ContDiff ℝ ∞ p) (f : ContDiff ℝ ∞ q) (i : Axis)
    (x : Velocity) : dx i (core ε p q) x = dx i p x + dx i q x := by
  have a := d.differentiable (by simp)
  have c := f.differentiable (by simp)
  unfold core
  rw [dx_add _ _ (f := fun y => p y + q y) (a.add c) (differentiable_const _),
    dx_add _ _ a c,dx_const,add_zero]

theorem core_lower (w : Packet ρ ε A p q) (x : Velocity) : ε^4 ≤ core ε p q x :=
  le_add_of_nonneg_left (add_nonneg (w.pos _) (w.nonneg _))

theorem core_far (w : Packet ρ ε A p q) (k : ε^2 * A ≤ 1) (u : ε ≤ 1)
    (e : 0 < ε) {x : Velocity} (t : 1 < ε^2 * ‖x‖) :
    core ε p q x ≤ (A+1) * ε^4 := by
  have v : A < ‖x‖ := lt_of_mul_lt_mul_left (k.trans_lt t) (sq_nonneg _)
  have a : 0 ≤ A := (w.pos x).trans (w.cap x)
  rw [core,w.away x v,zero_add,add_mul,one_mul]
  exact add_le_add_left ((w.small x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one e.le u (by decide : 4 ≤ 8)) a)) _

theorem core_residual (w : Packet ρ ε A p q) (e : 0 < ε) (u : ε ≤ 1) (a : ε ≤ ρ)
    (i : Axis) (x : Velocity) :
    |dx i q x - q x * (dx i p x / (p x + ε^4))| ≤ (A + A^2) * ε^7 := by
  have n : 0 ≤ A := (w.pos x).trans (w.cap x)
  have z : 0 < p x + ε^4 := add_pos_of_nonneg_of_pos (w.pos x) (by positivity)
  have m : |dx i p x / (p x + ε^4)| ≤ A / ε := by
    rw [abs_div,abs_of_pos z,div_le_div_iff₀ z e,mul_comm _ ε]
    exact (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans (w.d1 i x)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (w.nonneg x)]
  refine (add_le_add (w.flat i x) (mul_le_mul (w.small x) m (abs_nonneg _)
    (by positivity))).trans ?_
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one e.le u
    (by decide : 7 ≤ 8)) n
  refine (add_le_add_left l _).trans_eq ?_
  field_simp

private theorem quotient_split {w v a c s : ℝ} (m : 0 < w) (l : 0 < v) :
    w*v * ((w*c+v*a)/(w*v)-s)^2 ≤
      2 * v * ((a - w*s)^2 / w) + 2 * w * (c^2 / v) := by
  have j : (w*c+v*a)/(w*v)-s = (a-w*s)/w + c/v := by field_simp; ring
  rw [j]
  refine (mul_le_mul_of_nonneg_left (sq_sum _ _) (mul_pos m l).le).trans_eq ?_
  field_simp

theorem split (w : Packet ρ ε A p q) (h : b ∈ Ioc (0:ℝ) 1) (e : 0 < ε)
    (i : Axis) (x : Velocity) :
    cost b ε p q i x ≤
      2 * V b ε x * ((dx i q x - q x * (dx i p x / (p x + ε^4)))^2 / core ε p q x) +
      2 * core ε p q x * ((dx i (V b ε) x)^2 / V b ε x) := by
  have m := (pow_pos e 4).trans_le (core_lower w x)
  have l := (V_range h ε x).1
  have z : 0 < p x + ε^4 := add_pos_of_nonneg_of_pos (w.pos x) (by positivity)
  have j : dx i (core ε p q) x - core ε p q x * (dx i p x / (p x + ε^4)) =
      dx i q x - q x * (dx i p x / (p x + ε^4)) := by
    rw [core_dx _ w.smooth w.corr,core]
    field_simp
    ring
  have y : dx i (full b ε p q) x =
      core ε p q x * dx i (V b ε) x + V b ε x * dx i (core ε p q) x :=
    dx_mul i x ((core_smooth ε w.smooth w.corr).differentiable (by simp))
      ((V_smooth b ε).differentiable (by simp))
  rw [cost,y,← j]
  exact quotient_split m l

theorem residual_sq (w : Packet ρ ε A p q) (e : 0 < ε) (u : ε ≤ 1) (a : ε ≤ ρ)
    (i : Axis) (x : Velocity) :
    (dx i q x - q x * (dx i p x / (p x + ε^4)))^2 / core ε p q x ≤
      (A + A^2)^2 * ε^8 := by
  have z := (pow_pos e 4).trans_le (core_lower w x)
  rw [div_le_iff₀ z]
  have r := pow_le_pow_left₀ (abs_nonneg _) (core_residual w e u a i x) 2
  rw [sq_abs,mul_pow,← pow_mul] at r
  refine r.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (core_lower w x)
    (by positivity : 0 ≤ (A+A^2)^2*ε^8))
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one e.le u (by decide)) (sq_nonneg _)

theorem point_cost (w : Packet ρ ε A p q) (e : 0 < ε) (u : ε ≤ 1) (a : ε ≤ ρ)
    (k : ε^2 * A ≤ 1) (h : b ∈ Ioc (0:ℝ) 1) (l : 0 < L) (i : Axis) (x : Velocity)
    (j : (dx i (V b ε) x)^2 ≤ L * ε^4 * envelope b (ε^2 • x) * V b ε x) :
    cost b ε p q i x ≤ (2 * (A + A^2)^2 + 2 * (A+1) * L) * ε^8 * envelope b (ε^2 • x) := by
  have n : 0 ≤ A := (w.pos x).trans (w.cap x)
  have m := (V_range h ε x).1
  have f := envelope_nn b (ε^2 • x)
  have r := mul_le_mul (mul_le_mul_of_nonneg_left (V_le h u e x) (by norm_num : (0:ℝ) ≤ 2))
    (residual_sq w e u a i x)
    (div_nonneg (sq_nonneg _) ((pow_pos e 4).trans_le (core_lower w x)).le) (by positivity)
  have y : 2 * core ε p q x * ((dx i (V b ε) x)^2 / V b ε x) ≤
      2 * ((A+1) * ε^4) * (L * ε^4 * envelope b (ε^2 • x)) := by
    rcases le_or_gt (ε^2 * ‖x‖) 1 with t|t
    · rw [V_flat h t,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,mul_zero]
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (core_far w k u e t) (by norm_num))
      ((div_le_iff₀ m).mpr j) (div_nonneg (sq_nonneg _) m.le) (by positivity)
  exact (split w h e i x).trans ((add_le_add r y).trans_eq (by ring))

end KacLandau.Appendix.Printed.Tail
end

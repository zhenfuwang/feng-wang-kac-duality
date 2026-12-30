import KacLandau.PrintedTailCost

/-!
# Uniform estimates for the literal initial law in cutoff units

The outer space variable is ε²x, so its volume factor is ε⁻⁶.
The additive background has height ε⁴ and its relative Fisher density
is bounded by an integrable envelope times ε⁸.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Tail

variable {A ε ρ b : ℝ} {p q : Velocity → ℝ}

theorem full_smooth (b ε : ℝ) (d : ContDiff ℝ ∞ p) (f : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (full b ε p q) := (core_smooth ε d f).mul (V_smooth b ε)

theorem full_pos (w : Packet ρ ε A p q) (e : 0 < ε) (h : b ∈ Ioc (0:ℝ) 1)
    (x : Velocity) : 0 < full b ε p q x :=
  mul_pos ((pow_pos e 4).trans_le (core_lower w x)) (V_range h ε x).1

theorem full_cap (w : Packet ρ ε A p q) (e : 0 < ε) (u : ε ≤ 1)
    (h : b ∈ Ioc (0:ℝ) 1) (x : Velocity) :
    full b ε p q x ≤ p x + (A+1)*ε^4 := by
  have n : 0 ≤ A := (w.pos x).trans (w.cap x)
  refine (mul_le_of_le_one_right ((pow_pos e 4).trans_le (core_lower w x)).le
    (V_range h ε x).2).trans ?_
  rw [core,add_mul,one_mul,add_assoc]
  exact add_le_add_right (add_le_add_left ((w.small x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one e.le u (by decide : 4 ≤ 8)) n)) _) _

theorem cost_cont (w : Packet ρ ε A p q) (e : 0 < ε) (h : b ∈ Ioc (0:ℝ) 1) (i : Axis) :
    Continuous (cost b ε p q i) := by
  have f := full_smooth b ε w.smooth w.corr
  have g : Continuous (dx i (full b ε p q)) :=
    (f.continuous_fderiv (by simp)).clm_apply continuous_const
  have l : Continuous (dx i p) :=
    (w.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have z (x) : 0 < p x + ε^4 := add_pos_of_nonneg_of_pos (w.pos _) (by positivity)
  exact f.continuous.mul (((g.div f.continuous (fun x => (full_pos w e h x).ne')).sub
    (l.div (w.smooth.continuous.add continuous_const) (fun x => (z x).ne'))).pow 2)

theorem tail_bounds (A : ℝ) (a : 1 ≤ A) :
    ∃ C > 0, ∀ {b ε ρ : ℝ} {p q : Velocity → ℝ}, b ∈ Ioc (0:ℝ) (1/2) →
      0 < ε → ε ≤ 1 → ε ≤ ρ → ε^2 * A ≤ 1 → Packet ρ ε A p q →
      Integrable (full b ε p q) ∧ (∫ x, full b ε p q x) ≤ C * ε⁻¹^2 ∧
      (∀ x, full b ε p q x ≤ p x + C*ε^4) ∧
      ∀ i, Integrable (cost b ε p q i) ∧ (∫ x, cost b ε p q i x) ≤ C*ε^2 := by
  obtain ⟨L,l,j⟩ := slope
  obtain ⟨J,y,t⟩ := scaled_envelope
  let B := 2 * (A + A^2)^2 + 2 * (A+1) * L
  have n := zero_lt_one.trans_le a
  have s : 0 < B := by unfold B; positivity
  let C := max (A+1) (max (1+J) (B*J))
  have c : A+1 ≤ C := le_max_left _ _
  have m : 1+J ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have o : B*J ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(by positivity : 0 < A+1).trans_le c,?_⟩
  intro b ε ρ p q hb e u r k w
  have h : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨i,v⟩ := t b hb ε e
  have fn := full_pos w e h
  have f : Continuous (full b ε p q) := (full_smooth b ε w.smooth w.corr).continuous
  have d (x : Velocity) : full b ε p q x ≤ p x + q x + ε^4 * Tail.envelope b (ε^2 • x) := by
    rw [full,add_mul]
    exact add_le_add (mul_le_of_le_one_right (add_nonneg (w.pos _) (w.nonneg _))
      (V_range h ε x).2) (mul_le_mul_of_nonneg_left (V_le h u e x) (by positivity))
  have z := w.int.fun_add (i.const_mul (ε^4))
  have g : Integrable (full b ε p q) := z.mono' f.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (fn x).le).le.trans (d x))
  refine ⟨g,?_,fun x => (full_cap w e u h x).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right c (by positivity)) _),?_⟩
  · refine (integral_mono g z d).trans ?_
    rw [integral_add w.int (i.const_mul _),w.mass,integral_const_mul]
    have W := mul_le_mul_of_nonneg_right m (sq_nonneg ε⁻¹)
    refine le_trans ?_ W
    rw [add_mul,one_mul]
    refine add_le_add (one_le_pow₀ ((one_le_inv₀ e).mpr u)) ?_
    refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ ε^4)).trans_eq ?_
    field_simp
  intro i'
  have g' := i.const_mul (B * ε^8)
  have b' (x) := point_cost w e u r k h l i' x (j hb e u i' x)
  have f' : Integrable (cost b ε p q i') :=
    g'.mono' (cost_cont w e h i').aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (fn x).le (sq_nonneg _))).le.trans (b' x))
  refine ⟨f',(integral_mono f' g' b').trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ B * ε^8)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right o (sq_nonneg ε))
  exact le_of_eq (by field_simp)

end KacLandau.Appendix.Printed
end

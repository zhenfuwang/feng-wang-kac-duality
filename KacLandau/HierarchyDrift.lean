import KacLandau.HierarchyFar
import KacLandau.HierarchySums

/-! # The first derivatives of bounded smooth tests at the Coulomb endpoint -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Rows
variable {γ T M L A B : ℝ} {f : Curve} {a : ScalarField} {R : ℕ} {i j : Fin R}
    {U : ℝ → Config R → ℝ}

theorem close_bound (l : -3 ≤ γ) (v w : Velocity) (k : Axis) :
    |close γ k (v-w)| ≤ 2 * major v w ∧
    (‖v-w‖ * |close γ k (v-w)|)^2 ≤ 4 * major v w := by
  have y : 0 ≤ major v w := add_nonneg zero_le_one (singular_nn _)
  by_cases e : ‖v-w‖ < 1
  · rw [close,ite_eq_left e]
    by_cases z : v - w = 0
    · rw [z,drift_zero,abs_zero,mul_zero]
      constructor <;> nlinarith
    have p := norm_ne_zero_iff.mpr z
    have d := drift_le γ (v-w) k
    rw [← Real.rpow_add_one p] at d
    refine ⟨d.trans (mul_le_mul_of_nonneg_left (power_near (by linarith) e) (by norm_num)),?_⟩
    have q := mul_le_mul_of_nonneg_left d (norm_nonneg (v-w))
    rw [mul_left_comm,mul_comm ‖v-w‖ (‖v-w‖^(γ+1)),← Real.rpow_add_one p] at q
    refine (pow_le_pow_left₀ (by positivity) q 2).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast (norm_nonneg _),show (2:ℝ)^2=4 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_near (by push_cast; linarith) e) (by norm_num)
  rw [close,ite_eq_right e,abs_zero,mul_zero]
  constructor <;> nlinarith

def EdgeLip (i j : Fin R) (U : ℝ → Config R → ℝ) (B : ℝ) :=
  ∀ t, 0 < t → ∀ x, |U t x - U t (x ∘ Equiv.swap i j)| ≤ B * ‖x i - x j‖

theorem close_test (h : Regular f a) (d : i ≠ j) (l : -3 ≤ γ) (k : Axis)
    (m : Joint U) (p : 0 ≤ A) (b : ∀ t, 0 < t → ∀ x, |U t x| ≤ A) (lip : EdgeLip i j U B) :
    PairTest f T (fun t x => U t x * close γ k (x i - x j)) := by
  let J := fun t x => U t x * close γ k (x i - x j)
  have me : Joint J := by
    unfold Joint at *
    exact m.mul (by fun_prop)
  have bd (t) (ht : 0 < t) (x) : |J t x| ≤ A * 2 * major (x i) (x j) := by
    rw [show J t x = _ from rfl,abs_mul,mul_assoc]
    exact mul_le_mul (b t ht x) (close_bound l _ _ k).1 (abs_nonneg _) p
  refine ⟨?_,reduces_major h d me (mul_nonneg p (by norm_num)) (sq_nonneg B) bd ?_⟩
  · obtain ⟨C,_,cp⟩ := h.cap
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((major_pair (h.rap.at_time ht.1) (cp _ ht.1.le) d).1.const_mul (A*2)).mono'
      (me.at_time ht.1).aestronglyMeasurable (ae_of_all _ fun x =>
        (Real.norm_eq_abs _).le.trans (bd t ht.1 x))
  intro t ht x
  have z : close γ k (x j-x i) = -close γ k (x i-x j) := by
    rw [← neg_sub (x i) (x j)]
    simp only [close,norm_neg,drift_neg]
    split <;> simp
  simp only [sym,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,z,mul_neg,
    ← sub_eq_add_neg,← sub_mul,div_pow,mul_pow]
  have g := pow_le_pow_left₀ (abs_nonneg _) (lip t ht x) 2
  rw [sq_abs,mul_pow] at g
  have v := (close_bound l (x i) (x j) k).2
  rw [mul_pow,sq_abs] at v
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2^2)]
  exact (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans (by
    linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg B)])

theorem drift_test (h : Horizon γ T M L f a) (d : i ≠ j) (k : Axis)
    (m : Joint U) (p : 0 ≤ A) (b : ∀ t, 0 < t → ∀ x, |U t x| ≤ A) (lip : EdgeLip i j U B) :
    PairTest f T (fun t x => U t x * drift γ (x i - x j) k) := by
  have r := h.ref.toRegular
  have e (z) : drift γ z k = close γ k z + far γ k z := by
    unfold close far
    split <;> simp
  simp_rw [e,mul_add]
  exact (close_test r d h.ref.lower k m p b lip).add r (((far_square h d k).times r m b).test r)

end KacLandau.Hierarchy.Rows
end

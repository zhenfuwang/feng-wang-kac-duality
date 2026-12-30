import KacLandau.PrintedBase
import KacLandau.PrintedLoss
import KacLandau.LocalPower

/-! # Spatial integral of a mixed test generator

One coordinate stays in a fixed ball. Dilating the partner coordinate by
the square of the cutoff radius leaves a fixed integrable inverse-distance
majorant and a factor equal to the inverse fourth power of that radius.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Parabolic
open Metric

private theorem two_slots {f g : Velocity → ℝ} (i : Fin 2) (u : Integrable f)
    (v : Integrable g) :
    Integrable (fun x : Plane => f (x i) * g (x (other i))) ∧
      (∫ x : Plane, f (x i) * g (x (other i))) = (∫ y, f y) * ∫ y, g y := by
  have h : MeasurePreserving (fun x : Plane => (x i,x (other i))) volume
      ((volume : Measure Velocity).prod volume) := by
    fin_cases i
    · exact measurePreserving_finTwoArrow volume
    exact Measure.measurePreserving_swap.comp (measurePreserving_finTwoArrow volume)
  exact ⟨h.integrable_comp_of_integrable (u.mul_prod v),
    (mp_int h (u.mul_prod v)).trans (integral_prod_mul f g)⟩

private def coreBall (A : ℝ) : Velocity → ℝ :=
  (ball 0 (A+1)).indicator (fun _ => 1)

private theorem coreBall_int (A : ℝ) : Integrable (coreBall A) :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)

private theorem coreBall_nn (A : ℝ) (x : Velocity) : 0 ≤ coreBall A x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

private theorem coreBall_eq {A : ℝ} {x : Velocity} (h : ‖x‖ ≤ A) : coreBall A x = 1 :=
  indicator_of_mem (mem_ball_zero_iff.mpr (show ‖x‖ < A+1 by linarith)) _

private def farBound (x : Velocity) := 2 * coreBall 3 x + localPow (-1) x

private theorem farBound_int : Integrable farBound :=
  ((coreBall_int _).const_mul _).add (localPow_int (by norm_num))

private theorem farBound_nn (x : Velocity) : 0 ≤ farBound x :=
  add_nonneg (mul_nonneg (by norm_num) (coreBall_nn _ _)) (localPow_nn _ _)

private theorem farBound_le {x : Velocity} (e : ‖x‖ ≤ 3) : 1 + ‖x‖⁻¹ ≤ farBound x := by
  rw [farBound,coreBall_eq e]
  rcases lt_or_ge ‖x‖ 1 with h|h
  · rw [localPow,indicator_of_mem (mem_ball_zero_iff.mpr h),Real.rpow_neg_one]
    linarith
  linarith [inv_le_one_of_one_le₀ h,localPow_nn (-1) x]

theorem op_integral_bound (A : ℝ) (a : 1 ≤ A) :
    ∃ C > 0, ∀ {b L : ℝ} {φ : Plane → ℝ}, b ∈ Ioc (0:ℝ) 1 → 0 < L →
      ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ i : Fin 2,
      (∀ x : Plane, |op b φ x| ≤ L*((b^6)^2 + ‖x (other i)‖⁻¹)) →
      (∀ x, A < ‖x i‖ ∨ 3 < (b^6)^2*‖x (other i)‖ → op b φ x = 0) →
      (∫ x, |op b φ x|) ≤ C*L*((b^6)^4)⁻¹ := by
  let J := (∫ x, coreBall A x) * ∫ y, farBound y
  have n : 0 ≤ J := mul_nonneg (integral_nonneg (coreBall_nn _)) (integral_nonneg farBound_nn)
  refine ⟨J+A,add_pos_of_nonneg_of_pos n (zero_lt_one.trans_le a),?_⟩
  intro b L φ h l d k i bound van
  have p := pow_pos (pow_pos h.1 6) 2
  obtain ⟨m,z⟩ := two_slots i (coreBall_int A) (farBound_int.comp_smul p.ne')
  refine (integral_mono (op_int h d k).abs (m.const_mul (L*(b^6)^2)) ?_).trans ?_
  · intro x
    dsimp only
    by_cases u : A < ‖x i‖ ∨ 3 < (b^6)^2*‖x (other i)‖
    · rw [van x u,abs_zero]
      exact mul_nonneg (mul_nonneg l.le p.le)
        (mul_nonneg (coreBall_nn _ _) (farBound_nn _))
    push Not at u
    have v : ‖(b^6)^2 • x (other i)‖ ≤ 3 := by
      rw [norm_smul,Real.norm_of_nonneg p.le]
      exact u.2
    rw [coreBall_eq u.1,one_mul]
    refine (bound x).trans ?_
    have y := farBound_le v
    rw [norm_smul,Real.norm_of_nonneg p.le,mul_inv] at y
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left y (mul_nonneg l.le p.le))
    simp only [mul_add,mul_one,← mul_assoc,mul_inv_cancel_right₀ p.ne']
  rw [integral_const_mul,z,Measure.integral_comp_smul_of_nonneg volume farBound _ (hR := p.le),
    smul_eq_mul,dim_three]
  have y : 0 < b := h.1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_lt_one.trans_le a).le) l.le)
      (by positivity : 0 ≤ ((b^6)^4)⁻¹))
  unfold J
  field_simp

end KacLandau.Appendix.Printed
end

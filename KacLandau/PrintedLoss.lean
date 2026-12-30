import KacLandau.PrintedLossBarrier

/-! # Controlling the loss of the one-particle Fisher tests

The Gaussian part of the bound uses the supremum norm of the generator.
For the constant part its small density cancels the volume factor in the
integral estimate. This keeps the weak pairing error uniform in the scale.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Parabolic

private theorem pairing_bound {A D b L : ℝ} (a : 1 ≤ A) (d : 0 < D)
    (h : b ∈ Ioc (0:ℝ) 1) (l : 0 < L) {U J : Plane → ℝ}
    (n : ∀ x, 0 ≤ U x) (v : ∀ x, U x ≤ envelope A D x + (A+D)*D*(b^6)^4)
    (i : Integrable J) (s : ∀ x, |J x| ≤ L) (e : (∫ x, |J x|) ≤ L * ((b^6)^4)⁻¹) :
    ‖∫ x, U x * J x‖ ≤ ((∫ x, envelope A D x) + (A+D)*D) * L := by
  have m := zero_lt_one.trans_le a
  have p := h.1
  let B := (A+D)*D*(b^6)^4
  have z : 0 ≤ B := by unfold B; positivity
  have g := (envelope_int A D).mul_const L
  have j := i.abs.const_mul B
  refine (norm_integral_le_of_norm_le (g.add j) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (n _),Pi.add_apply]
    refine (mul_le_mul_of_nonneg_right (v x) (abs_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (s x) (envelope_nn _ _ _)) le_rfl
  rw [integral_add' g j,integral_mul_const,integral_const_mul,add_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left e z).trans_eq ?_)
  unfold B
  field_simp

theorem weak_loss (A D : ℝ) (a : 1 ≤ A) (d : 0 < D) :
    ∃ C > 0, ∀ {b T : ℝ} {G : Path} {R : Velocity → ℝ}, b ∈ Ioc (0:ℝ) 1 →
      0 < T → 2*(b^6)^2*T ≤ 1 → Scaled b G → G 0 = prod R → (∀ x, 0 < R x) →
      (∀ x, R x ≤ A+D*(b^6)^4) → (∀ x, A < ‖x‖ → R x ≤ D*(b^6)^4) →
      ∀ {φ : Plane → ℝ} {L : ℝ}, 0 < L → ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, |op b φ x| ≤ L) → (∫ x, |op b φ x|) ≤ L * ((b^6)^4)⁻¹ →
      ∀ t ∈ Icc 0 T, (∫ x, G 0 x * φ x) ≤ (∫ x, G t x * φ x) + C*L*T := by
  let C := (∫ x, envelope A D x) + (A+D)*D
  have p : 0 < C := add_pos_of_nonneg_of_pos (integral_nonneg (envelope_nn _ _))
    (mul_pos (add_pos (zero_lt_one.trans_le a) d) d)
  refine ⟨C,p,?_⟩
  intro b T G R h t w f i u v z φ L l c k s e r hr
  have eq := (f.eqn T t φ c k).2 r hr
  rw [resCut_eq h.1] at eq
  have bound (y : ℝ) (hy : y ∈ Ioc 0 r) :
      ‖∫ x, G y x * op b φ x‖ ≤ C * L :=
    pairing_bound a d h l (f.nn y)
      (scaled_barrier a d h w f i u v z ⟨hy.1.le,hy.2.trans hr.2⟩)
      (op_int h c k) s e
  have j := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top bound
  rw [Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left hr.1] at j
  linarith only [eq,(abs_le.mp j).1,mul_le_mul_of_nonneg_left hr.2 (mul_pos p l).le]

end KacLandau.Appendix.Printed
end

import KacLandau.Coefficients

/-! # The two terms with differentiated coefficients -/

noncomputable section
open Finset
namespace KacLandau.Window

variable {γ M N : ℝ} (w : Window γ) (b : Offset) {P : PDF Velocity}
    (s : Slice γ M N P) (a : Profile P.val) (v : Velocity)
include s a

theorem stretch_sq :
    (w.W v * b.stretch γ P v)^2 ≤
      (216 * budget M N ^ 2) * (w.J b P v + w.K b P v) * w.L b P v := by
  have k (i : Axis) : (contract (dA γ P.val v i) (hess P.val v)) ^ 2 ≤
      9 * (budget M N * br (γ+1) v) ^ 2 *
        (2 * b.g P v ^ 2 * (matSq (b.H P v) + b.S P v ^ 2)) :=
    (sq_contract (fun j k => sq_of_abs (s.dA_le a v j k i)) _).trans
      (mul_le_mul_of_nonneg_left (b.hess_sq a v) (by positivity))
  have e : (b.stretch γ P v)^2 ≤
      3 * (4 * b.S P v * (9 * (budget M N * br (γ+1) v) ^ 2 *
        (2 * b.g P v ^ 2 * (matSq (b.H P v) + b.S P v ^ 2)))) := by
    unfold Offset.stretch
    refine (sq_sum3 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3))
    rw [Offset.S,mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (k i) (by positivity)
  rw [← w.JK,Window.L,Offset.e,mul_pow]
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg (w.W v))).trans ?_
  have l := b.S_nn P v
  have q := matSq_nn (b.H P v)
  have r := mul_le_mul_of_nonneg_right (w.W_drift_sq v)
    (show 0 ≤ 216 * budget M N ^ 2 * b.g P v ^ 2 *
      (matSq (b.H P v) + b.S P v ^ 2) * b.S P v by positivity)
  linarith only [r]

theorem reaction_sq :
    (cBar γ P.val v * P v * b.tr P w.W v)^2 ≤
      (1152 * budget M N ^ 2) * (w.J b P v + w.L b P v) * momentDensity γ P v := by
  have h : (cBar γ P.val v * P v) ^ 2 * w.W v ^ 2 ≤
      budget M N ^ 2 * momentDensity γ P v * (w.U v * b.g P v) := by
    have d := sq_le_sq₀ (mul_nonneg (abs_nonneg _) (w.W_pos v).le)
      (mul_pos s.budget_pos (w.Z_pos v)).le |>.mpr (s.WC_le a v w)
    rw [mul_pow,sq_abs,mul_pow] at d
    have n := mul_le_mul d (show P v ^ 2 ≤ P v * b.g P v from
      (sq _).le.trans (mul_le_mul_of_nonneg_left (b.le_g P v) (P.nonneg v)))
      (sq_nonneg _) (by positivity)
    have p := mul_le_mul_of_nonneg_right (w.Z_sq v)
      (mul_nonneg (sq_nonneg (budget M N)) (mul_nonneg (P.nonneg v) (b.g_pos P v).le))
    unfold momentDensity
    linarith only [n,p]
  exact (w.tr_aux b v a w.W_test (w.dW v) h
    (mul_nonneg (sq_nonneg _) (momentDensity_nn _ _ _))).trans_eq (by ring)

theorem reaction_le :
    cBar γ P.val v * w.W v * ((b.g P v + P v) * b.S P v) ≤
      2 * budget M N * w.L b P v := by
  have k := (mul_le_mul_of_nonneg_right (le_abs_self (cBar γ P.val v)) (w.W_pos v).le).trans
    (s.WC_le a v w)
  have a₁ : 0 ≤ (b.g P v + P v) * b.S P v :=
    mul_nonneg (add_nonneg (b.g_pos _ _).le (P.nonneg _)) (b.S_nn _ _)
  have a₂ : (b.g P v + P v) * b.S P v ≤ (b.g P v + b.g P v) * b.S P v :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (b.le_g _ _)) (b.S_nn _ _)
  exact (mul_le_mul k a₂ a₁ (mul_pos s.budget_pos (w.Z_pos v)).le).trans_eq
    (by rw [L,Offset.e]; ring)

end KacLandau.Window
end

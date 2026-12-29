import KacLandau.Dissipation

/-! # Bounds for the weighted divergence of the logarithmic gradient -/

noncomputable section
open Finset
namespace KacLandau.Offset

variable (b : Offset) {P : PDF Velocity} (v : Velocity)

theorem tr_sq (a : Profile P.val) {W : Velocity → ℝ} (w : WeightTest W)
    (d : ∀ i, |dx i W v| ≤ 8 * W v) :
    b.tr P W v ^ 2 ≤ 1152 * W v ^ 2 * (matSq (b.H P v) + b.S P v) := by
  rw [b.tr_sum P W v a w]
  refine (sq_sum3_le (C := 128 * W v ^ 2 * (matSq (b.H P v) + b.S P v)) (fun i => ?_)).trans_eq
    (by ring)
  refine (sq_pair _ _).trans ?_
  rw [mul_pow,mul_pow]
  have h := mul_le_mul_of_nonneg_left (matSq_le (b.H P v) i i) (sq_nonneg (W v))
  have k := mul_le_mul (b.p_le P v i) (sq_of_abs (d i)) (sq_nonneg _) (b.S_nn _ _)
  linarith only [h,k,mul_nonneg (sq_nonneg (W v)) (matSq_nn (b.H P v))]

theorem dx_S_sq (a : Profile P.val) (i : Axis) :
    (dx i (b.S P) v)^2 ≤ 36 * b.S P v * matSq (b.H P v) := by
  rw [b.dx_S v i a]
  refine (sq_sum3_le (C := 4 * b.S P v * matSq (b.H P v)) (fun k => ?_)).trans_eq (by ring)
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul (b.p_le P v k) (matSq_le (b.H P v) i k) (sq_nonneg _) (b.S_nn _ _)]

theorem div_S_sq (a : Profile P.val) {W : Velocity → ℝ} (w : WeightTest W)
    (d : ∀ i, |dx i W v| ≤ 8 * W v) :
    ((∑ i, W v * b.p P i v * dx i (b.S P) v) + b.S P v * b.tr P W v)^2 ≤
      3000 * W v ^ 2 * b.S P v ^ 2 * (matSq (b.H P v) + b.S P v) := by
  have h : (∑ i, W v * b.p P i v * dx i (b.S P) v)^2 ≤
      324 * W v ^ 2 * b.S P v ^ 2 * matSq (b.H P v) := by
    refine (sq_sum3_le (C := 36 * W v ^ 2 * b.S P v ^ 2 * matSq (b.H P v))
      (fun i => ?_)).trans_eq (by ring)
    rw [mul_pow,mul_pow,mul_assoc]
    have t := mul_le_mul (b.p_le P v i) (b.dx_S_sq v a i) (sq_nonneg _) (b.S_nn _ _)
    exact (mul_le_mul_of_nonneg_left t (sq_nonneg (W v))).trans_eq (by ring)
  refine (sq_pair _ _).trans ?_
  rw [mul_pow]
  have k := mul_le_mul_of_nonneg_left (b.tr_sq v a w d) (sq_nonneg (b.S P v))
  have p := mul_nonneg (sq_nonneg (W v)) (sq_nonneg (b.S P v))
  linarith only [h,k,mul_nonneg p (matSq_nn (b.H P v)),mul_nonneg p (b.S_nn P v)]

end KacLandau.Offset

namespace KacLandau.Window

variable {γ : ℝ} (w : Window γ) (b : Offset) {P : PDF Velocity} (v : Velocity)

theorem tr_aux {W : Velocity → ℝ} (a : Profile P.val) (r : WeightTest W)
    (d : ∀ i, |dx i W v| ≤ 8 * W v) {c t : ℝ}
    (h : c^2 * W v ^ 2 ≤ t * (w.U v * b.g P v)) (n : 0 ≤ t) :
    (c * b.tr P W v)^2 ≤ 1152 * (w.J b P v + w.L b P v) * t := by
  rw [mul_pow]
  have k := mul_le_mul_of_nonneg_left (b.tr_sq v a r d) (sq_nonneg c)
  have p := mul_le_mul_of_nonneg_right h (add_nonneg (matSq_nn (b.H P v)) (b.S_nn P v))
  have q := mul_le_mul_of_nonneg_left (w.JL b P v) n
  linarith only [k,p,q]

theorem tr_Z (a : Profile P.val) :
    (P v * b.tr P w.Z v)^2 ≤ 1152 * (w.J b P v + w.L b P v) * momentDensity γ P v := by
  refine w.tr_aux b v a w.Z_test (w.dZ v) ?_ (momentDensity_nn _ _ _)
  have h := mul_le_mul_of_nonneg_left (w.Z_sq v) (sq_nonneg (P v))
  have k := mul_le_mul_of_nonneg_left (b.le_g P v)
    (mul_nonneg (momentDensity_nn γ P v) (w.U_pos v).le)
  unfold momentDensity at *
  linarith only [h,k]

theorem tr_W (a : Profile P.val) :
    b.tr P w.W v ^ 2 ≤ 1152 * (w.J b P v + w.L b P v) * (w.δ⁻¹ * b.ε⁻¹) := by
  have p := b.pos
  have q := w.pos
  have h : 1^2 * w.W v ^ 2 ≤ w.δ⁻¹ * b.ε⁻¹ * (w.U v * b.g P v) := by
    rw [one_pow,one_mul]
    refine (w.W_sq _).trans ?_
    calc
      _ = w.δ⁻¹ * b.ε⁻¹ * (w.U v * b.ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (b.g_ge P v) (w.U_pos v).le) (by positivity)
  simpa only [one_mul] using w.tr_aux b v a w.W_test (w.dW v) h (by positivity)

theorem div_US (a : Profile P.val) :
    (((∑ i, w.U v * b.p P i v * dx i (b.S P) v) + b.S P v * b.tr P w.U v) * P v)^2 ≤
      3000 * w.K b P v * (w.J b P v + w.L b P v) := by
  rw [mul_pow]
  have h := mul_le_mul (b.div_S_sq v a w.U_test (w.dU v))
    ((sq_le_sq₀ (P.nonneg v) (b.g_pos P v).le).mpr (b.le_g P v)) (sq_nonneg _)
    (by have := matSq_nn (b.H P v); have := b.S_nn P v; positivity)
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (w.JL b P v)
    (mul_nonneg (by norm_num) (w.K_nn _ _ _))))
  rw [w.K_eq]
  exact le_of_eq (by ring)

end KacLandau.Window
end

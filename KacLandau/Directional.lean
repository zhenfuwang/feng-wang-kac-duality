import KacLandau.Segments

/-! # Mixed derivative estimates for the segment argument -/

noncomputable section
open Finset
namespace KacLandau.Offset

variable (b : Offset) (P : PDF Velocity) (x y : Velocity) (i j : Axis)

theorem partial_sq : (dx i P.val x)^2 ≤ b.g P x * b.e P x := by
  rw [← b.g_mul P x i,mul_pow,e,sq (b.g P x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.p_le _ _ _) (b.g_pos _ _).le)
    (b.g_pos _ _).le

theorem e_sq : b.e P x ^ 2 ≤ b.g P x * b.diss P x := by
  have t := mul_le_mul_of_nonneg_left (b.fourth_le P x) (b.g_pos P x).le
  unfold e at *
  linarith only [t]

variable {P}

theorem partial2_sq (a : Profile P.val) : (dx i (dx j P.val) x)^2 ≤ 2 * b.g P x * b.diss P x := by
  rw [dx_dx i j x a.smooth]
  refine (matSq_le _ _ _).trans ((b.hess_sq a x).trans ?_)
  rw [diss,sq (b.g P x)]
  have h := mul_le_mul_of_nonneg_left (b.S_nn P x) (sq_nonneg (b.g P x))
  linarith only [h]

theorem partial_e_sq (a : Profile P.val) :
    (dx i (b.e P) x)^2 ≤ 150 * b.e P x * b.diss P x := by
  rw [b.dx_e _ _ a,b.de_eq]
  have h : (∑ k, 2 * b.p P k x * dx k (dx i P.val) x)^2 ≤
      72 * b.e P x * b.diss P x := by
    refine (sq_sum3_le (C := 8 * b.e P x * b.diss P x) (fun k => ?_)).trans_eq (by ring)
    rw [mul_pow,mul_pow,e]
    have m := mul_le_mul (b.p_le P x k) (b.partial2_sq x k i a) (sq_nonneg _) (b.S_nn _ _)
    linarith only [m]
  have l : (b.S P x * dx i P.val x)^2 ≤ b.e P x * b.diss P x := by
    rw [mul_pow]
    have d := mul_le_mul_of_nonneg_left (b.partial_sq P x i) (sq_nonneg (b.S P x))
    have e := mul_le_mul_of_nonneg_left (b.fourth_le P x) (b.e_nn P x)
    unfold Offset.e at *
    linarith only [d,e]
  refine (sq_diff _ _).trans ?_
  linarith only [h,l,mul_nonneg (b.e_nn P x) (b.diss_nn P x)]

variable {B : ℝ}

theorem mixed_e (a : Profile P.val) (m : ∀ v, b.g P v ≤ B) :
    |dx i P.val x * dx j (b.e P) y| ≤ 13 * B * (b.diss P x + b.diss P y) := by
  have d := b.diss_nn P x
  have l := b.diss_nn P y
  have t := b.e_nn P x
  have u := b.e_nn P y
  have s := (b.g_pos P x).trans_le (m x)
  have k (v) : b.e P v ^ 2 ≤ B * b.diss P v :=
    (b.e_sq P v).trans (mul_le_mul_of_nonneg_right (m v) (b.diss_nn _ _))
  have r : b.e P x * b.e P y ≤ B * (b.diss P x + b.diss P y) := by
    linarith only [sq_nonneg (b.e P x-b.e P y),k x,k y,mul_nonneg s.le d,mul_nonneg s.le l]
  have q := (b.partial_sq P x i).trans (mul_le_mul_of_nonneg_right (m x) t)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow]
  refine (mul_le_mul q (b.partial_e_sq y j a) (sq_nonneg _) (by positivity)).trans ?_
  have z := mul_le_mul_of_nonneg_left r (mul_nonneg s.le l)
  have g := mul_le_mul_of_nonneg_left (show b.diss P y ≤ b.diss P x + b.diss P y from le_add_of_nonneg_left d)
    (mul_nonneg (sq_nonneg B) (add_nonneg d l))
  linarith only [z,g,mul_nonneg (sq_nonneg B) (sq_nonneg (b.diss P x + b.diss P y))]

theorem mixed_hess (a : Profile P.val) (m : ∀ v, b.g P v ≤ B) (k : Axis) :
    |dx i (dx k P.val) x * dx j (dx k P.val) y| ≤ B * (b.diss P x + b.diss P y) := by
  have e (v l) : dx l (dx k P.val) v ^ 2 ≤ 2 * B * b.diss P v :=
    (b.partial2_sq v l k a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (m _) (by norm_num)) (b.diss_nn _ _))
  have h := sq_nonneg (|dx i (dx k P.val) x| - |dx j (dx k P.val) y|)
  rw [abs_mul]
  rw [sub_sq,sq_abs,sq_abs] at h
  linarith only [h,e x i,e y j]

end KacLandau.Offset
end

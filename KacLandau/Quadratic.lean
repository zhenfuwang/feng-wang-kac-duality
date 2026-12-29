import KacLandau.Divergence

/-! # Elementary scalar and finite dimensional estimates -/

noncomputable section
open Finset
namespace KacLandau

theorem sq_pair (x y : ℝ) : (x+y)^2 ≤ 2 * (x^2 + y^2) :=
  by nlinarith only [sq_nonneg (x-y)]

theorem sq_diff (x y : ℝ) : (x-y)^2 ≤ 2 * (x^2 + y^2) :=
  by nlinarith only [sq_nonneg (x+y)]

theorem sq_of_abs {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 :=
  sq_le_sq.mpr (h.trans (le_abs_self _))

theorem sum3_le {u : Vec} {C : ℝ} (h : ∀ i, u i ≤ C) : (∑ i, u i) ≤ 3 * C := by
  simpa [Axis,nsmul_eq_mul] using sum_le_card_nsmul univ u C (fun i _ => h i)

theorem abs_sum3 {u : Vec} {C : ℝ} (h : ∀ i, |u i| ≤ C) : |∑ i, u i| ≤ 3 * C :=
  (abs_sum_le_sum_abs _ _).trans (sum3_le h)

theorem sq_sum3 (u : Vec) : (∑ i, u i)^2 ≤ 3 * ∑ i, u i ^ 2 := by
  simp only [Axis,Fin.sum_univ_three]
  nlinarith only [sq_nonneg (u 0 - u 1),sq_nonneg (u 0 - u 2),sq_nonneg (u 1 - u 2)]

theorem sq_sum3_le {u : Vec} {C : ℝ} (h : ∀ i, u i ^ 2 ≤ C) :
    (∑ i, u i)^2 ≤ 9 * C := by
  refine (sq_sum3 u).trans ?_
  linarith only [sum3_le (u := fun i => u i ^ 2) h]

theorem vecSq_le (u : Vec) (i : Axis) : u i ^ 2 ≤ vecSq u :=
  single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem matSq_row (H : Mat) (i : Axis) : vecSq (H i) ≤ matSq H :=
  single_le_sum (f := fun j => vecSq (H j)) (fun _ _ => vecSq_nn _) (mem_univ i)

theorem matSq_le (H : Mat) (i j : Axis) : H i j ^ 2 ≤ matSq H :=
  (vecSq_le (H i) j).trans (matSq_row H i)

theorem sq_contract {A : Mat} {C : ℝ} (d : ∀ i j, A i j ^ 2 ≤ C) (H : Mat) :
    (contract A H)^2 ≤ 9 * C * matSq H := by
  unfold contract
  refine (sq_sum3 _).trans ?_
  rw [matSq,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans (mul_le_mul_of_nonneg_left (sq_sum3 _) (by norm_num : (0:ℝ) ≤ 3)) ?_
  rw [vecSq,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (d i j) (sq_nonneg (H i j))]

theorem sq_young {u A B D η : ℝ} (e : 0 < η) (a : 0 ≤ A) (n : 0 ≤ B)
    (d : 0 ≤ D) (h : u^2 ≤ D * A * B) : u ≤ η*A + D/η*B := by
  apply (le_abs_self _).trans
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  refine h.trans ?_
  have t : D * A * B = η * A * (D / η * B) := by field_simp
  rw [t]
  nlinarith only [sq_nonneg (η*A),sq_nonneg (D/η*B),
    mul_nonneg (mul_nonneg e.le a) (mul_nonneg (div_nonneg d e.le) n)]

theorem sq_young' {u A B D η : ℝ} (e : 0 < η) (a : 0 ≤ A) (n : 0 ≤ B)
    (d : 0 ≤ D) (h : u^2 ≤ D * A * B) : -u ≤ η*A + D/η*B :=
  sq_young e a n d (by rwa [neg_sq])

end KacLandau
end

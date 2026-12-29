import KacLandau.TraceBound

/-! # Uniform coefficient bounds in the weighted evolution identity -/

noncomputable section
open Finset
namespace KacLandau

def budget (M L : ℝ) := 10 * powerConst M L + chargeBudget M L

namespace Slice

variable {P : PDF Velocity} {γ M L : ℝ} (s : Slice γ M L P)
    (a : Profile P.val) (v : Velocity) (i j k : Axis)
include s

theorem budget_ge : 1 ≤ budget M L := by
  unfold budget
  linarith only [powerConst_ge s.one s.large,chargeBudget_ge s.one s.large]

theorem budget_pos : 0 < budget M L := zero_lt_one.trans_le s.budget_ge

include a

theorem A_le : |aBar γ P.val v i j| ≤ budget M L * br (γ+2) v := by
  refine (s.a_bound a.rap v i j).trans (mul_le_mul_of_nonneg_right ?_ (br_pos _ _).le)
  unfold budget
  linarith only [powerConst_ge s.one s.large,chargeBudget_ge s.one s.large]

theorem B_le : |bBar γ P.val v i| ≤ budget M L * br (γ+1) v := by
  refine (s.b_bound a.rap v i).trans (mul_le_mul_of_nonneg_right ?_ (br_pos _ _).le)
  unfold budget
  linarith only [powerConst_ge s.one s.large,chargeBudget_ge s.one s.large]

theorem dA_le : |dA γ P.val v k i j| ≤ budget M L * br (γ+1) v :=
  (s.da_bound a v k i j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (zero_le_one.trans (chargeBudget_ge s.one s.large))) (br_pos _ _).le)

theorem C_le : |cBar γ P.val v| ≤ budget M L * br (driftOrder γ) v :=
  (s.c_bound v a).trans <| mul_le_mul
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans (powerConst_ge s.one s.large))))
    (br_mono (driftOrder_ge_zero _) v) (br_pos _ _).le s.budget_pos.le

theorem WC_le (w : Window γ) : |cBar γ P.val v| * w.W v ≤ budget M L * w.Z v := by
  rw [w.Z_eq]
  exact (mul_le_mul_of_nonneg_right (s.C_le a v) (w.W_pos v).le).trans_eq (by ring)

theorem adj_le (w : Window γ) :
    |adjoint γ P.val w.W v| ≤ 1416 * budget M L * w.Z v := by
  have m : |contract (aBar γ P.val v) (second w.W v)| ≤ 3 * (3 * (152 * budget M L * w.Z v)) := by
    refine abs_sum3 (u := fun i => ∑ j, aBar γ P.val v i j * second w.W v i j)
      fun i => abs_sum3 fun j => ?_
    rw [abs_mul,w.Z_eq]
    have d := (s.A_le a v i j).trans
      (mul_le_mul_of_nonneg_left (br_mono (driftOrder_ge γ) v) s.budget_pos.le)
    exact (mul_le_mul d (w.ddW v i j) (abs_nonneg _) ((abs_nonneg _).trans d)).trans_eq (by ring)
  have n : |dot (bBar γ P.val v) (grad w.W v)| ≤ 3 * (8 * budget M L * w.Z v) := by
    refine abs_sum3 (u := fun i => bBar γ P.val v i * dx i w.W v) fun i => ?_
    rw [abs_mul,w.Z_eq]
    have d := (s.B_le a v i).trans (mul_le_mul_of_nonneg_left
      (br_mono (show γ + 1 ≤ driftOrder γ by linarith [driftOrder_ge γ]) v) s.budget_pos.le)
    exact (mul_le_mul d (w.dW v i) (abs_nonneg _) ((abs_nonneg _).trans d)).trans_eq (by ring)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [m,n]

end Slice

theorem Offset.hess_sq (b : Offset) {P : PDF Velocity} (a : Profile P.val) (v : Velocity) :
    matSq (hess P.val v) ≤ 2 * b.g P v ^ 2 * (matSq (b.H P v) + b.S P v ^ 2) := by
  unfold matSq vecSq Offset.S
  rw [sq (∑ i, _),sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [b.hess_eq v i j a,mul_pow,← mul_pow (b.p P i v) (b.p P j v)]
  exact (mul_le_mul_of_nonneg_left (sq_pair (b.H P v i j) (b.p P i v * b.p P j v)) (sq_nonneg (b.g P v))).trans_eq (by ring)

end KacLandau
end

import KacLandau.Directional

/-! # The cancellation at equal velocities -/

noncomputable section
open Finset
namespace KacLandau

theorem dir_product {f g : Velocity → ℝ} {x y : Velocity} (z : Velocity) {C : ℝ}
    (h : ∀ i j, |dx i f x * dx j g y| ≤ C) :
    |dir z f x * dir z g y| ≤ 9 * ‖z‖^2 * C := by
  rw [dir_sum_axes,dir_sum_axes,sum_mul_sum]
  refine le_trans (abs_sum3 (C := 3 * (‖z‖^2 * C)) fun i => abs_sum3 fun j => ?_) (by exact le_of_eq (by ring))
  rw [mul_mul_mul_comm,abs_mul]
  refine mul_le_mul ?_ (h i j) (abs_nonneg _) (sq_nonneg _)
  rw [abs_mul,sq]
  exact mul_le_mul (axis_bound _ _) (axis_bound _ _) (abs_nonneg _) (norm_nonneg _)

namespace Offset
variable (b : Offset) (P : PDF Velocity) (v w : Velocity)

/-- The difference of regularized scores at the two velocities. -/
def gap (v w : Velocity) : Vec := fun i => b.p P i v - b.p P i w

theorem gap_formula :
    b.g P v * b.g P w * vecSq (b.gap P v w) =
      (∑ i, (dx i P.val v - dx i P.val w)^2) - (P v-P w) * (b.e P v - b.e P w) := by
  have q : P v-P w = b.g P v - b.g P w := by unfold g; ring
  rw [q,e,e,S,S,vecSq,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← b.g_mul P v i,← b.g_mul P w i,gap]
  ring

variable {P} {B : ℝ} (a : Third P.val) (m : ∀ x, b.g P x ≤ B)
include a m

theorem pair_deriv (i : Axis) :
    (dx i P.val v - dx i P.val w)^2 ≤ 18 * ‖v-w‖^2 * B * average (b.diss P) v w := by
  have d := a.rapidTest.derivatives i
  have t := segment_product d d (b.diss_rap a.toProfile).cont v w (K := 9 * ‖v-w‖^2 * B)
    (fun x y => (dir_product (v-w) (fun j k => b.mixed_hess x y j k a.toProfile m i)).trans_eq
      (by ring))
  rw [← sq,abs_of_nonneg (sq_nonneg _)] at t
  linarith only [t]

theorem pair_energy :
    |(P v - P w) * (b.e P v - b.e P w)| ≤ 234 * ‖v-w‖^2 * B * average (b.diss P) v w := by
  have t := segment_product a.short (b.e_test a).toShortTest (b.diss_rap a.toProfile).cont v w
    (K := 9 * ‖v-w‖^2 * (13 * B)) (fun x y =>
      (dir_product (v-w) (fun j k => b.mixed_e x y j k a.toProfile m)).trans_eq (by ring))
  linarith only [t]

theorem gap_le :
    P v * P w * vecSq (b.gap P v w) ≤ 288 * ‖v-w‖^2 * B * average (b.diss P) v w := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (b.le_g P v) (b.le_g P w)
    (P.nonneg w) (b.g_pos _ _).le) (vecSq_nn _)).trans ?_
  rw [b.gap_formula P v w]
  have h := sum3_le (u := fun i => (dx i P.val v - dx i P.val w)^2) (b.pair_deriv v w a m)
  linarith only [h,(abs_le.mp (b.pair_energy v w a m)).1]

end Offset
end KacLandau
end

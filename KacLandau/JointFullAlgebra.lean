import KacLandau.JointFullSector

/-! # Algebraic square completion for logarithmic angular derivatives -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def size (p : Axis → ℝ) := ∑ k, p k ^ 2

def correction (p : Axis → ℝ) (a b : Axis) :=
  (if a = b then size p else 0) - 2 * (p a * p b)

theorem correction_sq (p : Axis → ℝ) :
    (∑ a, ∑ b, correction p a b ^ 2) = 3 * size p ^ 2 := by
  simp [correction,size,Axis,Fin.sum_univ_three]
  ring

theorem pair_sq (p : Axis → ℝ) :
    (∑ a, ∑ b, (p a * p b) ^ 2) = size p ^ 2 := by
  simp only [mul_pow,← mul_sum,← sum_mul,size]
  ring

theorem matrix_product (p : Axis → ℝ) (H : Axis → Axis → ℝ) :
    (∑ a, ∑ b, H a b * correction p a b) =
      ∑ a, (H a a * size p - 2 * ∑ b, H a b * (p a * p b)) := by
  simp only [correction,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
    sum_ite_eq,Finset.mem_univ,ite_true,mul_left_comm (H _ _) 2,← mul_sum]

theorem square_sum {s : ℝ} (p : Axis → ℝ) (H : Axis → Axis → ℝ) :
    0 ≤ 3 * (∑ a, ∑ b, H a b ^ 2) +
      4 * s * (∑ a, (H a a * size p - 2 * ∑ b, H a b * (p a * p b))) +
      4 * s ^ 2 * size p ^ 2 := by
  have k := sum_nonneg (s := univ) fun a _ => sum_nonneg (s := univ) fun b _ =>
    sq_nonneg (3 * H a b + 2 * s * correction p a b)
  have e (a b) : (3 * H a b + 2 * s * correction p a b)^2 =
      9 * H a b ^ 2 + 12 * s * (H a b * correction p a b) +
      4 * s ^ 2 * correction p a b ^ 2 := by ring
  simp only [e,sum_add_distrib,← mul_sum,correction_sq,matrix_product] at k
  linarith only [k]

theorem transform_sq {s : ℝ} (p : Axis → ℝ) (H : Axis → Axis → ℝ) :
    5 * (∑ a, ∑ b, H a b ^ 2) ≤
      8 * (∑ a, ∑ b, (H a b - s * (p a * p b)) ^ 2) +
      4 * ∑ b, (2 * s * ∑ a, H a b * (p a * p b) +
        s * H b b * size p - s ^ 2 * p b ^ 2 * size p) := by
  have k (a b) : (H a b - s * (p a * p b)) ^ 2 =
      H a b ^ 2 - 2 * s * (H a b * (p a * p b)) + s ^ 2 * (p a * p b)^2 := by ring
  have j (b) : s * H b b * size p = s * (H b b * size p) := by ring
  have l (b) : s ^ 2 * p b ^ 2 * size p = (s ^ 2 * size p) * p b ^ 2 := by ring
  have m := square_sum (s := s) p H
  simp only [sum_sub_distrib,← mul_sum] at m
  simp only [k,j,l,sum_sub_distrib,sum_add_distrib,← mul_sum,pair_sq]
  rw [sum_comm (f := fun b a => H a b * (p a * p b))]
  rw [show ∑ i, p i ^ 2 = size p from rfl]
  linarith only [m]

end KacLandau.JointFisher.Angular.Full
end

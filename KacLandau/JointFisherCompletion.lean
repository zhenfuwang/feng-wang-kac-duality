import KacLandau.JointFisherCenterData

/-! # A square completion for the relative angular gradients -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

/-- Differentiating the orthogonality of the three angular derivatives
controls their radial projection. This gives the pointwise Fisher sign
when the absolute logarithmic slope of the collision frequency is at most two. -/
theorem completion (z : Velocity) (v : Axis → ℝ) (D : Axis → Axis → ℝ)
    (b : ℝ) (a : z ≠ 0) (lo : -2 ≤ γ) (hi : γ ≤ 2)
    (o : (∑ j, z j * v j) = 0)
    (e : ∀ c, (∑ j, z j * D c j) = -(b * v c)) :
    0 ≤ ∑ c, ∑ j, D c j * (D c j + γ * b * z c / ‖z‖^2 * v j) := by
  let r := ‖z‖^2
  let V := ∑ j, v j ^ 2
  let U (c : Axis) := γ * b * z c / r
  have p : 0 < r := pow_pos (norm_pos_iff.mpr a) _
  have nr : (∑ j, (z j)^2) = r := (EuclideanSpace.real_norm_sq_eq z).symm
  have h (c : Axis) : b^2 * v c^2 ≤
      r * (∑ j, D c j * (D c j + U c * v j)) + γ^2*b^2/(4*r) * V * z c^2 := by
    let W (j) := D c j + U c/2 * v j
    have k := sum_mul_sq_le_sq_mul_sq univ z.ofLp W
    have q : (∑ j, z j * W j) = -(b * v c) := by
      simp only [W,mul_add,sum_add_distrib,e,mul_left_comm (z _) (U c / 2),← mul_sum,o,
        mul_zero,add_zero]
    rw [q,nr,neg_sq,mul_pow] at k
    refine k.trans_eq ?_
    simp only [V,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold W U
    field_simp
    ring
  let B := ∑ c, ∑ j, D c j * (D c j + U c * v j)
  have s : b^2 * V ≤ r * B + γ^2*b^2/(4*r) * V * r := by
    have k := sum_le_sum (s := univ) (fun c _ => h c)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,nr] at k
    exact k
  have q : γ^2*b^2/(4*r) * V * r ≤ b^2 * V := by
    have v0 : 0 ≤ V := sum_nonneg (fun _ _ => sq_nonneg _)
    have j : γ ^ 2 ≤ 4 := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right j (mul_nonneg (sq_nonneg b) v0)]
  change 0 ≤ B
  exact nonneg_of_mul_nonneg_right (by linarith only [q,s] : 0 ≤ r * B) p

end JointFisher.Angular

end KacLandau
end

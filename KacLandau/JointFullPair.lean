import KacLandau.JointFullCross

/-! # Cartesian Fisher dissipation dominates the integrated angular form -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


variable {γ : ℝ} {x : Config n}

theorem slot_lower (γ : ℝ) (e : z i j x ≠ 0) (d : ContDiff ℝ 1 f) (k : Fin n) :
    power i j γ x * ((∑ a, cross (z i j x) (grad f x k) a ^ 2) -
      (γ * dz i j k * f x)^2 / 4) ≤ ‖z i j x‖ ^ 2 * slot γ i j f x k := by
  rw [scaled_partial γ i j e d]
  exact mul_le_mul_of_nonneg_left (radial _ _ _) (by unfold power; positivity)

theorem slot_total (γ : ℝ) (r : i ≠ j) (e : z i j x ≠ 0) (d : ContDiff ℝ 1 f) :
    (power i j γ x / ‖z i j x‖ ^ 2) * (2 * J i j f x - (γ^2/2) * f x ^ 2) ≤
    form f (fun y => power i j γ y * f y) x := by
  have l := slot_lower γ e d i
  have u := slot_lower γ e d j
  simp only [dz,ite_true,ite_eq_right r,ite_eq_right r.symm,sub_zero,zero_sub,mul_one] at l u
  have m : 0 ≤ power i j γ x := by unfold power; positivity
  have s := mul_le_mul_of_nonneg_left (cross_le i j f x) m
  have z' : 0 < ‖z i j x‖ ^ 2 := pow_pos (norm_pos_iff.mpr e) _
  have b : slot γ i j f x i + slot γ i j f x j ≤ ∑ k, slot γ i j f x k := by
    rw [← Finset.sum_pair r]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ y
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at y
    apply nonneg_of_mul_nonneg_right _ z'
    rw [scaled_partial γ i j e d]
    simp only [dz,ite_eq_right y.1,ite_eq_right y.2,sub_zero,mul_zero,zero_mul,add_zero]
    exact mul_nonneg m (sum_nonneg fun _ _ => mul_nonneg z'.le (sq_nonneg _))
  rw [form,Fintype.sum_prod_type]
  refine le_trans ?_ b
  rw [div_mul_eq_mul_div,div_le_iff₀ z']
  linarith only [l,u,s]

def pairLoss (γ : ℝ) (i j : Fin n) (f : Config n → ℝ) (x : Config n) :=
  f x * ∑ k : Axis, loss γ (i,j,(axis k).1,(axis k).2) (potential f) x

theorem bound (γ : ℝ) (r : i ≠ j) (e : z i j x ≠ 0) (d : ContDiff ℝ 3 f)
    (p : ∀ x, 0 < f x) :
    power i j γ x / ‖z i j x‖ ^ 2 * balance γ i j f x ≤ pairLoss γ i j f x := by
  have s (k : Axis) : power i j γ x / ‖z i j x‖ ^ 2 *
      (2 * J i j (Y i j k (potential f)) x - γ^2/2 * (Y i j k (potential f) x)^2) ≤
      loss γ (i,j,(axis k).1,(axis k).2) (potential f) x :=
    slot_total γ r e (one (Y_two _ _ k (log_diff d p)))
  have m := mul_le_mul_of_nonneg_left (sum_le_sum (s := Finset.univ) fun k _ => s k) (p x).le
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at m
  unfold pairLoss balance K
  refine le_trans (le_of_eq ?_) m
  unfold J
  ring

theorem loss_double (γ : ℝ) (i j : Fin n) (f : Config n → ℝ) (x : Config n) :
    f x * (∑ a : Axis, ∑ b : Axis, loss γ (i,j,a,b) (potential f) x) =
    2 * pairLoss γ i j f x := by
  simp only [pairLoss,Axis,Fin.sum_univ_three,loss_same,show axis 0 = (1,2) by rfl,
    show axis 1 = (2,0) by rfl,show axis 2 = (0,1) by rfl,
    loss_flip i j γ (potential f) x 0 1,loss_flip i j γ (potential f) x 1 2,
    loss_flip i j γ (potential f) x 2 0]
  ring

end KacLandau.JointFisher.Angular.Full
end

import KacLandau.JointFullLocal

/-! # Summing the Fisher loss over all pairs under an energy cutoff -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


variable {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x)

include lo hi d p

theorem pair_integrable (s : Weight i j w) (e : EvenPair i j f) :
    Integrable (fun x => w x * pairLoss γ i j f x) := by
  by_cases r : i = j
  · subst j; simp [pair_zero]
  have m : EvenPair i j (potential f) := fun x => congrArg Real.log (e x)
  have k (a b : Axis) : Integrable (fun x => w x * f x * loss γ (i,j,a,b) (potential f) x) := by
    simp only [loss,form,mul_sum]
    refine integrable_finsetSum _ fun l _ => ?_
    exact local_integrable lo hi r a b l.1 l.2 (log_diff d p) m
      s.compact.mul_right (s.smooth.mul (one d))
  simp only [pairLoss,← mul_assoc,mul_sum]
  exact integrable_finsetSum _ fun a _ => k _ _

omit lo hi d p in
def totalLoss (γ : ℝ) (f : Config n → ℝ) (x : Config n) :=
  f x * (∑ l, loss γ l (potential f) x)

omit lo hi d p in
theorem totalLoss_eq (γ : ℝ) (f w : Config n → ℝ) :
    (fun x => w x * totalLoss γ f x) =
      (fun x => ∑ i, ∑ j, 2 * (w x * pairLoss γ i j f x)) := by
  funext x
  rw [totalLoss,Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,loss_double,mul_left_comm]

theorem total_integrable (s : ∀ i j, Weight i j w) (e : ∀ i j, EvenPair i j f) :
    Integrable (fun x => w x * totalLoss γ f x) := by
  rw [totalLoss_eq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (pair_integrable lo hi d p (s i j) (e i j)).const_mul _

theorem total_pos (s : ∀ i j, Weight i j w) (e : ∀ i j, EvenPair i j f) :
    0 ≤ Q w (totalLoss γ f) := by
  have k (i j) := pair_integrable lo hi d p (s i j) (e i j)
  rw [Q,totalLoss_eq,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (k i j).const_mul 2)]
  refine sum_nonneg fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (k i j).const_mul 2)]
  refine sum_nonneg fun j _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg (by norm_num) (pair_nonneg lo hi (e i j) d p (s i j) (k i j))

end KacLandau.JointFisher.Angular.Full
end

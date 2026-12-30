import KacLandau.JointFullSum

/-! # Fisher first variation for symmetric densities, including the Coulomb endpoint -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


open Barrier

theorem global_pos {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (e : ∀ i j, EvenPair i j f)
    (b : Integrable (totalLoss γ f)) :
    0 ≤ ∫ x, totalLoss γ f x := by
  have s (k : ℕ) (i j : Fin n) : Weight i j (cutoff k) :=
    ⟨one (cutoff_smooth k),cutoff_compact k,fun _ => shellCut_nn _ _,
      fun a b t x => cutoff_hit k (i,j,a,b) x t⟩
  have t := tendsto_integral_of_dominated_convergence (fun x => ‖totalLoss γ f x‖)
    (fun k => (total_integrable lo hi d p (s k) e).1) b.norm (fun k => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cutoff k x from shellCut_nn _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (shellCut_le _ _))
    (ae_of_all _ fun x => cutoff_limit x (totalLoss γ f x))
  exact ge_of_tendsto t (.of_forall fun k => total_pos lo hi d p (s k) e)

theorem derivative_le {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (e : ∀ i j, EvenPair i j f)
    (b : ∀ l, Integrable (tangent l (flux γ l f)))
    (a : Integrable (variation (potential f) (landauMaster γ n f))) :
    (∫ x, variation (potential f) (landauMaster γ n f) x) ≤ 0 := by
  by_cases n0 : (n:ℝ) = 0
  · refine (integral_congr_ae (g := fun _ => 0) ?_).le.trans (by simp)
    filter_upwards [master_variation γ d p] with x hx
    rw [hx,n0,div_zero]
  let U (x : Config n) := ∑ l, tangent l (flux γ l f) x
  let V := variation (potential f) (landauMaster γ n f)
  have u : Integrable U := integrable_finsetSum _ fun l _ => b l
  have k (l) : (∫ x, tangent l (flux γ l f) x) = 0 :=
    remove l (fun _ h => flux_diff l γ d p h) (b l)
  have z : (∫ x, U x) = 0 := by
    unfold U
    rw [integral_finsetSum _ (fun l _ => b l)]
    simp [k]
  have t : (fun x => U x - (n:ℝ) * V x) =ᵐ[volume] fun x => 2 * totalLoss γ f x := by
    filter_upwards [master_variation γ d p] with x hx
    unfold V U totalLoss
    rw [hx,mul_div_cancel₀ _ n0]
    ring
  have r' : Integrable (totalLoss γ f) := by
    apply ((u.sub (a.const_mul (n:ℝ))).div_const 2).congr
    filter_upwards [t] with x hx
    simp only [Pi.sub_apply]
    rw [hx]
    ring
  have m := integral_congr_ae t
  rw [integral_sub u (a.const_mul (n:ℝ)),integral_const_mul,integral_const_mul,z] at m
  apply nonpos_of_mul_nonpos_right _ (lt_of_le_of_ne' (Nat.cast_nonneg n) n0)
  change _ * (∫ x, V x) ≤ _
  linarith only [m,global_pos lo hi d p e r']

end KacLandau.JointFisher.Angular.Full
end

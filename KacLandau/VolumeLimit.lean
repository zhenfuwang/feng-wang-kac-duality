import KacLandau.BackwardLimit
import KacLandau.Gaussian

/-!
# A backward representative for all Lebesgue-integrable pairings

Choose the weak L² limit under a single strictly positive Gaussian product
law. For a compactly supported continuous density, division by that Gaussian
is an admissible L² test. Uniform boundedness of the backward functions then
extends the identity to L¹ with respect to volume.
-/

noncomputable section
open MeasureTheory Filter

namespace KacLandau

/-- At a fixed elapsed time the backward functional is represented by a
pointwise symmetric test. The representative works for every L¹ datum. -/
theorem volume_backward_limit {n : ℕ} (γ t : ℝ) (w : Test (Config n))
    (hw : ∀ σ : Perm n, ∀ x, w (x ∘ σ) = w x) :
    ∃ Φ : Test (Config n), (∀ σ : Perm n, ∀ x, Φ (x ∘ σ) = Φ x) ∧
      ∀ g : Config n → ℝ, Integrable g → (collisions γ n).value g w t = pair g Φ := by
  let P := Equilibrium.law.tensor n
  have hp (x : Config n) : 0 < P x := by
    change 0 < ∏ i, Equilibrium.law (x i)
    exact Finset.prod_pos fun i _ =>
      mul_pos (inv_pos.mpr Equilibrium.mass_pos) (Equilibrium.pos (x i))
  have hc : Continuous P.val := by
    have c : Continuous Equilibrium.law.val :=
      continuous_const.mul Equilibrium.smooth.continuous
    change Continuous (fun x : Config n => ∏ i, Equilibrium.law (x i))
    exact continuous_finsetProd _ fun i _ => c.comp (continuous_apply i)
  obtain ⟨Φ,s,l,_⟩ := backward_limit γ t w hw Equilibrium.law.prob
  rw [← PDF.prob_tensor] at l
  have local_eq (f : Config n → ℝ) (k : HasCompactSupport f) (d : Continuous f) :
      (collisions γ n).value f w t = pair f Φ := by
    have b : HasCompactSupport (f / P.val) := by
      rw [div_eq_mul_inv]
      exact k.mul_right
    have j : MemLp (f / P.val) 2 P.prob :=
      (d.div hc fun x => (hp x).ne').memLp_of_hasCompactSupport b
    have e (v : Test (Config n)) :
        (∫ x, v x * (f / P.val) x ∂P.prob) = pair f v := by
      rw [P.expect,pair]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change P x * (v x * (f x / P x)) = f x * v x
      rw [mul_comm (v x),← mul_assoc,mul_div_cancel₀ _ (hp x).ne']
    rw [← e Φ]
    exact tendsto_nhds_unique ((collisions γ n).limit
      (d.integrable_of_hasCompactSupport k) w t) ((l _ j).congr fun m => e _)
  refine ⟨Φ,s,fun g hg => ?_⟩
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨f,k,d,e⟩ := lOne_approx hg (half_pos he)
  have i := d.continuous.integrable_of_hasCompactSupport (μ := volume) k
  refine (abs_sub_le _ (pair f Φ) _).trans ?_
  rw [zero_add,← add_halves ε,abs_sub_comm (pair f Φ)]
  refine add_le_add ?_ ((pair_diff hg i Φ).trans e)
  rw [← local_eq f k d.continuous]
  exact ((collisions γ n).diff hg i w t).trans e

end KacLandau
end

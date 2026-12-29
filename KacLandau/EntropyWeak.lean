import KacLandau.EntropyWeakTime

/-!
# Appendix A. The entropy inequality with an actual weak score

The same family of minimum-norm weak angular scores works on every
subinterval starting at zero. No smoothness or positivity is required
of the limiting densities. Time measurability is expressed through the
squared norm and the distributional pairings with fixed compact fields.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {χ : ℝ → ℝ} {γ T : ℝ} {G : ℝ → PDF (Config n)}

theorem weak_pairing_continuous (c : Cut χ) (p : PairContinuous T G)
    (v : ∀ s, ScoreSpace (G s))
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 T), WeakScore γ (G s) (v s))
    {k : ℕ} (u : Field n k) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 T) ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 T), ⟪v s,u.vector γ c (G s)⟫ = L s := by
  have d : ContinuousOn (fun s => u.linear γ (G s)) (Icc 0 T) := by
    refine (((p _ (u.int γ c)).sub (p _ ((u.scale (-1)).int γ c))).div_const 4).congr ?_
    intro s _
    dsimp only [Pi.sub_apply]
    rw [u.cost_eq γ c (G s),(u.scale (-1)).cost_eq γ c (G s),
      Field.vector_scale,Field.linear_scale,neg_one_smul,norm_neg]
    ring
  exact ⟨_,d,h.mono fun s hs => (weakScore_iff c (v s)).mp hs k u⟩

theorem scores_on_interval (c : Cut χ) (p : PairContinuous T G) (z : 0 ≤ T)
    (b : ∀ t ∈ Icc 0 T, BddAbove (⋃ k, costs γ G t k)) :
    ∃ v : ∀ s, ScoreSpace (G s),
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), WeakScore γ (G s) (v s)) ∧
      IntegrableOn (fun s => ‖v s‖^2) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, ‖v s‖^2) = dissipation γ G t := by
  obtain ⟨v,h,i,_,a⟩ := weak_scores c p (b T (right_mem_Icc.mpr z))
  refine ⟨v,h,i,fun t ht => ?_⟩
  have q : PairContinuous t G := fun φ j => (p φ j).mono (Icc_subset_Icc_right ht.2)
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  obtain ⟨u,w,j,e,_⟩ := weak_scores c q (b t ht)
  have r := i.mono_set sub
  refine le_antisymm (le_trans ?_ e.le)
    (minimal_score c q (ae_restrict_of_ae_restrict_of_subset sub h) r)
  refine integral_mono_ae r j ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub a,w] with s hs hw
  exact hs _ hw

end KacLandau.Barrier.Entropy

namespace KacLandau.Appendix
open Barrier Barrier.Entropy

/-- The weak solution constructed by Gaussian regularization admits a
distributional angular score. Its integrated squared norm is the exact
variational dissipation. -/
theorem weak_score_solution {γ T M : ℝ} {n : ℕ} {P : PDF Velocity}
    (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (ip : Integrable kinetic P.prob)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (G : ℝ → PDF (Config n)) (v : ∀ s, ScoreSpace (G s)),
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧ G 0 = P.tensor n ∧
      PairContinuous T G ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), WeakScore γ (G s) (v s)) ∧
      IntegrableOn (fun s => ‖v s‖^2) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, ‖v s‖^2) = dissipation γ G t ∧
        (G t).entropy + (∫ s in Ioc 0 t, ‖v s‖^2) ≤ n * P.entropy := by
  obtain ⟨Q,U,G,_,_,u,_,e,_,w,l,d⟩ := weak_entropy_from_classical sol lo hi p ip m b
  have c : PairContinuous T G := fun φ i =>
    (l φ i).continuousOn (Frequently.of_forall fun j => (u j).pair_continuous φ i)
  obtain ⟨v,h,i,r⟩ := scores_on_interval (γ := γ) (u 0).cut c p
    (fun t ht => ⟨_,(d t ht).2.2.1.1⟩)
  refine ⟨G,v,w,e,c,h,i,fun t ht => ⟨r t ht,?_⟩⟩
  rw [r t ht]
  exact (d t ht).2.2.2.2.2

end KacLandau.Appendix
end

import KacLandau.AppendixInitialLimit
import KacLandau.IntegratedSystem

/-!
# Convergence of the entire sequence under uniqueness

Use the same compactness argument along an arbitrary cofinal sequence
of regularization indices. A bad sequence of times is excluded by the
uniform convergence in the compactness theorem.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Barrier
variable {n : ℕ} {T γ M : ℝ} {χ : ℝ → ℝ}
  {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}
  {P₀ : PDF (Config n)}

theorem Approximation.converges (h : Approximation γ χ T P F) (cut : Truncation χ)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (p₀ : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (p : 0 < T) (unique : UniqueIntegrated (landauMaster γ n) T P₀ G)
    {φ : Config n → ℝ} (i : Integrable φ) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  rw [eventually_atTop]
  by_contra! bad
  choose κ lower t ht fail using bad
  have k : Tendsto κ atTop atTop := tendsto_atTop_mono lower tendsto_id
  have a : Along γ χ T (P ∘ κ) (F ∘ κ) κ := fun j => h (κ j)
  have b : WeakTests (P ∘ κ) atTop P₀ := fun ψ d c => (initial ψ d c).comp k
  obtain ⟨U,u,y⟩ := a.exists_limit k cut lo hi b hc p₀ (fun j => cap (κ j))
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp (y _ i) ε he).exists
  have e := u.eq unique.toIntegratedWeak p (unique.unique U u) (ht j)
  have w := hj _ (ht j)
  rw [e] at w
  exact (fail j).not_gt w

end KacLandau.Barrier
end

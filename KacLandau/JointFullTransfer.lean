import KacLandau.JointFullExistence
import KacLandau.JointRecoveryLimit

/-! # Passage to the unique weak solution for a sequence of smooth frequencies -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ T M t : ℝ} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)} {φ : Config n → ℝ}

variable {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {r : ℕ → ℝ}

/-- Any sequence tending to zero has uniform convergence of integrable tests
to every bounded integrated solution with the limiting initial density. -/
theorem Flow.converges (h : Flow γ T P F r) (hk : Sizes r)
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (initial : WeakTests P atTop P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (p : 0 < T) (g : IntegratedWeak (landauMaster γ n) T P₀ G) (i : Integrable φ) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  rw [eventually_atTop]
  by_contra! bad
  choose κ lower t ht fail using bad
  have k : Tendsto κ atTop atTop := tendsto_atTop_mono lower tendsto_id
  have a : Flow γ T (P ∘ κ) (F ∘ κ) (r ∘ κ) := fun j => h (κ j)
  have d : Sizes (r ∘ κ) := hk.select k
  have b : WeakTests (P ∘ κ) atTop P₀ := fun ψ v c => (initial ψ v c).comp k
  obtain ⟨U,u,y⟩ := a.exists_limit d lo hi b hc p₀ (fun j => cap (κ j))
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp (y _ i) ε he).exists
  have w := hj _ (ht j)
  have e := u.eq g p ((g.unique_master lo hi p).unique U u) (ht j)
  rw [e] at w
  exact (fail j).not_gt w


theorem Flow.fisher_le (h : Flow γ T P F r) (hk : Sizes r)
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (initial : WeakTests P atTop P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (p : 0 < T) (g : IntegratedWeak (landauMaster γ n) T P₀ G)
    (b : ∀ C, P₀.jointFisher < C → ∀ᶠ m in atTop, (P m).jointFisher ≤ C)
    (k : ∀ m, AntitoneOn (fun s => (F m s).jointFisher) (Ici 0)) (ht : t ∈ Icc 0 T) :
    (G t).jointFisher ≤ P₀.jointFisher := by
  refine le_of_forall_gt_imp_ge_of_dense (fun C d =>
    PDF.jointFisher_le_of_tendsto (l := atTop) (G := fun m => F m t) (fun φ c v =>
      (h.converges hk lo hi initial hc p₀ cap p g (c.integrable_of_hasCompactSupport v)).tendsto_at ht) ?_)
  filter_upwards [b C d] with m hm
  have y := k m (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.1) ht.1
  exact y.trans ((PDF.same_jointFisher (h m).initial).le.trans hm)

theorem weak_fisher_of_recovery (g : IntegratedWeak (landauMaster γ n) T P₀ G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (initial : WeakTests P atTop P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (cap : ∀ m x, P m x ≤ M)
    (b : ∀ C, P₀.jointFisher < C → ∀ᶠ m in atTop, (P m).jointFisher ≤ C)
    (d : ∀ m, ContDiff ℝ ∞ (P m).val)
    (l : ∀ m, ∃ c A : ℝ, 0 < c ∧ ∀ x, c * Equilibrium.law.tensor n x ≤ P m x ∧
      P m x ≤ A * Equilibrium.law.tensor n x)
    (e : ∀ m, Exchangeable (P m).prob) (ht : t ∈ Icc 0 T) :
    (G t).jointFisher ≤ P₀.jointFisher := by
  choose c A j y using l
  choose U u z w _ using fun m => soft_flow lo hi (radius_pos m) (radius_sizes.range m).2
    (d m) (j m) (y m) (e m) (cap m)
  have q : Flow γ T P U radius := fun m => u m T p
  exact q.fisher_le radius_sizes lo hi initial hc p₀
    (fun m s hs => ae_of_all _ (z m s hs.1)) p g b w ht

end KacLandau.JointFisher.Recovery
end

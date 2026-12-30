import KacLandau.AppendixNextConvergence

/-!
# The vanishing viscosity limit through all positive real parameters

A failure of uniformity on the time interval would produce a sequence
of bad parameters converging to zero. Each such sequence has the same
limit by compactness and uniqueness. Energy cutoffs also give convergence
for arbitrary bounded measurable tests.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau
open Barrier

variable {n : ℕ} {γ T M : ℝ} {χ : ℝ → ℝ}
  {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)} {φ : Config n → ℝ}

namespace Barrier

private theorem uniform_at_zero {X : Type*} {s : Set X} {f : ℝ → X → ℝ} {g : X → ℝ}
    (h : ∀ r : ℕ → ℝ, (∀ m, r m ∈ Ioc 0 1) → Tendsto r atTop (𝓝 0) →
      TendstoUniformlyOn (fun m => f (r m)) g atTop s) :
    TendstoUniformlyOn f g (𝓝[>] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ d
  apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
  by_contra! bad
  have e (m : ℕ) : ∃ ε ∈ Ioc (0:ℝ) (min 1 (radius m)),
      ¬ ∀ x ∈ s, dist (g x) (f ε x) < δ := by
    have p := radius_pos m
    exact not_subset.mp (bad _ (show 0 < min 1 (radius m) by positivity))
  choose r b z using e
  have w := h r (fun m => ⟨(b m).1,((b m).2.trans (min_le_left _ _))⟩)
    (squeeze_zero (fun m => (b m).1.le) (fun m => (b m).2.trans (min_le_right _ _)) radius_lim)
  obtain ⟨m,y⟩ := (Metric.tendstoUniformlyOn_iff.mp w δ d).exists
  exact z m y


section Sequence

variable {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {r : ℕ → ℝ}

/-- Any sequence tending to zero has uniform convergence of integrable tests
to every bounded integrated solution with the limiting initial density. -/
theorem Viscous.converges (h : Viscous γ χ T P F r) (hk : Sizes r)
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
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
  have a : Viscous γ χ T (P ∘ κ) (F ∘ κ) (r ∘ κ) := fun j => h (κ j)
  have d : Sizes (r ∘ κ) := hk.select k
  have b : WeakTests (P ∘ κ) atTop P₀ := fun ψ v c => (initial ψ v c).comp k
  obtain ⟨U,u,y⟩ := a.exists_limit d cut lo hi b hc p₀ (fun j => cap (κ j))
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp (y _ i) ε he).exists
  have w := hj _ (ht j)
  have e := u.eq g p ((g.unique_master lo hi p).unique U u) (ht j)
  rw [e] at w
  exact (fail j).not_gt w

end Sequence

variable {P : ℝ → PDF (Config n)} {F : ℝ → ℝ → PDF (Config n)}

/-- Uniform convergence as a real positive viscosity tends to zero.
The initial densities at positive parameters may be correlated. -/
theorem continuum_converges
    (h : ∀ ε ∈ Ioc (0:ℝ) 1, IntegratedWeak (regularized γ ε χ n) T (P ε) (F ε))
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (initial : WeakTests P (𝓝[>] 0) P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (cap : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ᵐ x, F ε t x ≤ M)
    (p : 0 < T) (g : IntegratedWeak (landauMaster γ n) T P₀ G)
    (test : Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B)) :
    TendstoUniformlyOn (fun ε t => ∫ x, φ x ∂(F ε t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  refine uniform_at_zero fun r hr small => ?_
  have a : Viscous γ χ T (P ∘ r) (F ∘ r) r := fun j => h _ (hr j)
  have v : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small,Eventually.of_forall fun j => (hr j).1⟩
  have b : WeakTests (P ∘ r) atTop P₀ := fun ψ d k => (initial ψ d k).comp v
  have z (ψ : Config n → ℝ) (i : Integrable ψ) :=
    a.converges ⟨hr,small⟩ cut lo hi b hc p₀ (fun j => cap _ (hr j)) p g i
  rcases test with i | ⟨d,B,e⟩
  · exact z φ i
  exact g.uniform_bounded_tests z d e

theorem continuum_limit
    (h : ∀ ε ∈ Ioc (0:ℝ) 1, IntegratedWeak (regularized γ ε χ n) T (P ε) (F ε))
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (initial : WeakTests P (𝓝[>] 0) P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (cap : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ᵐ x, F ε t x ≤ M)
    (p : 0 < T) :
    ∃ G : ℝ → PDF (Config n), UniqueIntegrated (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun ε t => ∫ x, φ x ∂(F ε t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  have a : Viscous γ χ T (P ∘ radius) (F ∘ radius) radius := fun j => h _ (radius_sizes.range j)
  have v : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_lim,Eventually.of_forall fun j => radius_pos j⟩
  have b : WeakTests (P ∘ radius) atTop P₀ := fun ψ d k => (initial ψ d k).comp v
  obtain ⟨G,g,_⟩ := a.exists_limit radius_sizes cut lo hi b hc p₀
    (fun j => cap _ (radius_sizes.range j))
  exact ⟨G,g.unique_master lo hi p,fun _ test =>
    continuum_converges h cut lo hi initial hc p₀ cap p g test⟩

end Barrier

namespace Appendix

/-- Passage from classical solutions to the full real-parameter limit.
Only the initial densities require a prescribed bound. For each viscosity
the maximum principle and conservation of mass produce the corresponding
probability laws and propagate this bound on the whole time interval. -/
theorem classical_continuum_limit
    {P : ℝ → PDF (Config n)} {F : ℝ → ℝ → Config n → ℝ}
    (h : ∀ ε ∈ Ioc (0:ℝ) 1, ClassicalSolution γ ε χ T (F ε))
    (cut : Truncation χ) (c : Continuous χ) (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (initial : WeakTests P (𝓝[>] 0) P₀) (hc : 0 < M) (p₀ : ∀ᵐ x, P₀ x ≤ M)
    (init : ∀ ε ∈ Ioc (0:ℝ) 1, F ε 0 = (P ε).val)
    (b : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x, P ε x ≤ M)
    (rhs : ∀ ε ∈ Ioc (0:ℝ) 1, ContinuousOn (fun u : ℝ × Config n =>
      regularized γ ε χ n (F ε u.1) u.2) (Icc 0 T ×ˢ univ)) :
    ∃ G : ℝ → PDF (Config n), UniqueIntegrated (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun ε t => ∫ x, F ε t x * φ x)
          (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  have laws (ε : ℝ) : ∃ U : ℝ → PDF (Config n), ε ∈ Ioc 0 1 →
      IntegratedWeak (regularized γ ε χ n) T (P ε) U ∧
      (∀ t ∈ Icc 0 T, (U t).val = F ε t) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x, U t x ≤ M) := by
    by_cases e : ε ∈ Ioc (0:ℝ) 1
    · obtain ⟨U,u⟩ := regularized_law_of_size e (h ε e) cut c z lo hi p.le
        (init ε e) (b ε e) (rhs ε e)
      exact ⟨U,fun _ => u⟩
    exact ⟨fun _ => P ε,fun i => (e i).elim⟩
  choose U u using laws
  obtain ⟨G,g,w⟩ := continuum_limit (F := U) (fun ε e => (u ε e).1)
    cut lo hi initial hc p₀ (fun ε e => (u ε e).2.2) p
  refine ⟨G,g,fun φ test => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hd
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w φ test) δ hd,
    Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε he e
  intro t ht
  have q := he t ht
  rw [PDF.expect (U ε t),(u ε e).2.1 t ht] at q
  exact q

end Appendix
end KacLandau
end

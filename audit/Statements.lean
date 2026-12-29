import KacLandau

/-! Check the primary theorem types in a fresh import. -/

open KacLandau Filter MeasureTheory Set
open scoped Topology ContDiff

#check KacLandau.paper
#check KacLandau.Article.bounded_tests
#check KacLandau.Article.sqrt_version
#check KacLandau.Article.coulomb
#check KacLandau.Article.classical_fisher
#check KacLandau.Article.entropy_integrable
#check KacLandau.Article.couplings
#check KacLandau.Article.uniform
#check KacLandau.Article.main_results
#check KacLandau.Article.theorem_1_1
#check KacLandau.Article.corollary_1_3
#check KacLandau.Article.theorem_1_4
#check KacLandau.Article.exists_family
#check KacLandau.Article.duality
#check KacLandau.Article.theorem_1_1_duality
#check KacLandau.Article.proposition_2_2
#check KacLandau.Article.proposition_2_3_weak_star
#check KacLandau.Article.proposition_2_3
#check KacLandau.Duality.identity
#check KacLandau.Cluster.lemma_2_4
#check KacLandau.main_results
#check KacLandau.contiguous_and_chaotic
#check KacLandau.theorem_1_1
#check KacLandau.corollary_1_3
#check KacLandau.theorem_1_4

#check KacLandau.MaxwellMolecules.well_posed
#check KacLandau.MaxwellMolecules.uniform
#check KacLandau.Equilibrium.solution
#check KacLandau.Equilibrium.example_all

#print axioms KacLandau.paper
#print axioms KacLandau.Article.bounded_tests
#print axioms KacLandau.Article.sqrt_version
#print axioms KacLandau.Article.coulomb
#print axioms KacLandau.Article.classical_fisher
#print axioms KacLandau.Article.entropy_integrable
#print axioms KacLandau.Article.couplings
#print axioms KacLandau.NormalSystem.transport_formula
#print axioms KacLandau.RootFisher.score
#print axioms KacLandau.WeakPair.square
#print axioms KacLandau.UniqueCb.compact
#print axioms KacLandau.Equilibrium.stationary
#print axioms KacLandau.Equilibrium.family
#print axioms KacLandau.Equilibrium.particle
#print axioms KacLandau.Equilibrium.example_all
#print axioms KacLandau.MaxwellMolecules.well_posed
#print axioms KacLandau.MaxwellMolecules.uniform
#print axioms KacLandau.Article.main_results
#print axioms KacLandau.Article.uniform
#print axioms KacLandau.Article.theorem_1_1
#print axioms KacLandau.Article.corollary_1_3
#print axioms KacLandau.Article.theorem_1_4
#print axioms KacLandau.Article.exists_family
#print axioms KacLandau.SmoothSolution.reference
#print axioms KacLandau.integrated_family_iff
#print axioms KacLandau.exists_particle_law
#print axioms KacLandau.main_results
#print axioms KacLandau.contiguous_and_chaotic
#print axioms KacLandau.theorem_1_1
#print axioms KacLandau.corollary_1_3
#print axioms KacLandau.theorem_1_4
#print axioms KacLandau.Reference.pair_estimate
#print axioms KacLandau.uniform_fisher
#print axioms KacLandau.Article.theorem_1_1_duality
#print axioms KacLandau.Article.proposition_2_2
#print axioms KacLandau.Article.proposition_2_3_weak_star
#print axioms KacLandau.Article.proposition_2_3
#print axioms KacLandau.Duality.identity
#print axioms KacLandau.Cluster.lemma_2_4
#print axioms KacLandau.Reference.directedKernel_eq
#print axioms KacLandau.Reference.directed_cancellation
#print axioms KacLandau.directed_tensor_defect
#print axioms KacLandau.Duality.derivative_integrable
#print axioms KacLandau.Cluster.expansion
#print axioms KacLandau.Cluster.centered
#print axioms KacLandau.Cluster.orthogonal
#print axioms KacLandau.Cluster.parseval
#print axioms KacLandau.Cluster.restrict_norm
#print axioms KacLandau.Duality.signed_terminal
#print axioms KacLandau.Duality.variance_limit
#print axioms KacLandau.backward_limit
#print axioms KacLandau.Duality.concentration
#print axioms KacLandau.Article.duality
#print axioms KacLandau.Duality.initial_pairing
#print axioms KacLandau.Represents.weak
#print axioms KacLandau.Represents.signed_weak
#print axioms KacLandau.volume_backward_limit
#print axioms KacLandau.Duality.product_limit

section
open KacLandau.Article
variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
  (h : SmoothSolution γ M f a) (sys : IntegratedFamily γ T (f 0) F)
  (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (hT : 0 < T)
  (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k)
include h sys info moment hT ht

include hk in
example (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x : Config k, ((F n t).marginal (f t) k x - (f t).tensor k x) *
      ∏ i, φ (x i)) atTop (𝓝 0) :=
  Article.theorem_1_1 h sys info moment hT t ht k hk φ d c

include hk in
example :
    Tendsto (fun n => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k)) atTop (𝓝 0) :=
  Article.corollary_1_3 h sys info moment hT t ht k hk

example :
    Tendsto (fun n => (F n t).entropy / n) atTop (𝓝 (f t).entropy) :=
  (Article.theorem_1_4 h sys info moment hT t ht).1

include hk in
example :
    Tendsto (fun n => ∫ x : Config k, |(F n t).marginal (f t) k x - (f t).tensor k x|)
      atTop (𝓝 0) :=
  (Article.theorem_1_4 h sys info moment hT t ht).2 k hk

omit ht in
example :
    TendstoUniformlyOn (fun n t => (F n t).entropy / n) (fun t => (f t).entropy)
      atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).entropy

omit ht in
include hk in
example :
    TendstoUniformlyOn (fun n t => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k))
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).wasserstein k hk

omit ht in
include hk in
example :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|) (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).strong k hk

omit ht in
include hk in
example (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * ∏ i, φ (x i))
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).weak k hk φ d c

end

-- Public C_b² example from README.md
example {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (hi : FiniteFisher γ (f 0)) (hm : HighMoment γ (f 0)) (hp : 0 < T)
    (k : ℕ) (hk : 1 ≤ k) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|)
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.bounded_tests h hi hm hp sys).strong k hk

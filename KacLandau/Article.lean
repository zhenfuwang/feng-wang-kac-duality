import KacLandau.BoundedTests
import KacLandau.StrongTrace
import KacLandau.UniformResults
import KacLandau.Main

/-!
# X. Feng and Z. Wang, Kac's Program for the Landau Equation

Main results of arXiv:2506.14309v2, §1.3. This is the public paper-level
interface. The reference solution is C¹ in the actual Schwartz space for
positive times and has the prescribed initial datum in distributions.
The numbered statements use the integrated particle equation. `paper` uses
all bounded C² tests as in the formulation immediately before (1.4).

* `Article.theorem_1_1`, `Article.corollary_1_3`, `Article.theorem_1_4` state
  the four limits for every fixed observation time.
* `Article.uniform` strengthens them to uniform convergence on [0,T].
* `Article.exists_family` constructs a convergent family without particle
  uniqueness. Uniqueness identifies the given family in the numbered results.
* `paper` below exposes the initial moment, score, and Schwartz assumptions
  without requiring any internal regularity or a priori estimate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap
namespace KacLandau
namespace Article

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : IntegratedFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (hT : 0 < T)
include h sys info moment hT

/-- Uniform strengthening of all the conclusions. -/
theorem uniform : UniformChaos T F f :=
  uniform_results (h.reference moment)
    ((integrated_family_iff h.lower h.upper hT).mp sys) info moment hT

/-- The three numbered results, simultaneously. -/
theorem main_results : ∀ t ∈ Icc 0 T, Chaos (fun n => F n t) (f t) :=
  fun _ ht => (uniform h sys info moment hT).at_time ht

/-- Theorem 1.1, propagation of chaos. -/
theorem theorem_1_1 (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k)
    (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * ∏ i, φ (x i)) atTop (𝓝 0) :=
  (main_results h sys info moment hT t ht).weak k hk φ d c

/-- Corollary 1.3, quadratic Wasserstein convergence. -/
theorem corollary_1_3 (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k)) atTop (𝓝 0) :=
  (main_results h sys info moment hT t ht).wasserstein k hk

/-- Theorem 1.4, entropic chaos and strong propagation of chaos. -/
theorem theorem_1_4 (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => (F n t).entropy / n) atTop (𝓝 (f t).entropy) ∧
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n => ∫ x : Config k, |(F n t).marginal (f t) k x - (f t).tensor k x|)
        atTop (𝓝 0) := by
  have d := main_results h sys info moment hT t ht
  exact ⟨d.entropy,d.strong⟩

omit sys in
/-- Existence of a convergent family, without assuming any particle solutions. -/
theorem exists_family :
    ∃ G : Ensemble, (∀ n, IntegratedWeak (landauMaster γ n) T ((f 0).tensor n) (G n)) ∧
      UniformChaos T G f :=
  exists_uniform (h.reference moment) info moment hT

omit sys in
/-- The test class in the main text, including noncompact test functions. -/
theorem bounded_tests (q : CbFamily γ T (f 0) F) : UniformChaos T F f :=
  uniform_results (h.reference moment) (q.master h.lower h.upper hT) info moment hT

end Article

/-- Direct input form of the paper. `f 0` is the initial density and `p`
is its weak logarithmic gradient. The bounds at time zero and positive
times can be different. Only the energy part of normalization is needed in
addition to the probability law built into `PDF`. -/
theorem paper {γ T : ℝ} (range : γ ∈ Icc (-3) 1) (hT : 0 < T)
    (f : Curve) (F : Ensemble)
    (initial : ∃ B : ℝ, ∀ᵐ x, f 0 x ≤ B)
    (bounded : ∃ A : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x, f t x ≤ A)
    (energy : ∀ t, 0 ≤ t → NormalEnergy (f t))
    (trace : WeakTests f (𝓝[>] 0) (f 0))
    (S D : ℝ → 𝓢(Velocity,ℝ))
    (value : ∀ t, 0 < t → (S t : Velocity → ℝ) = (f t).val)
    (diff : ∀ t, 0 < t → HasDerivAt S (D t) t)
    (cont : ContinuousOn D (Ioi 0))
    (equation : ∀ t, 0 < t → ∀ v, D t v = landau γ (f t).val v)
    (master : ∀ n : ℕ, 0 < n →
      UniqueCb γ T ((f 0).tensor n) (F n))
    (p : Velocity → Vec) (meas : ∀ i, Measurable (fun v => p v i))
    (weak : ∀ i, WeakPartial i (f 0).val (fun v => f 0 v * p v i))
    (fisher : Integrable (fun v => br (max (-γ) (2*γ+6)) v * vecSq (p v)) (f 0).prob)
    (m : ℝ) (high : max 6 (2*γ+8) < m) (moment : Integrable (br m) (f 0).prob) :
    UniformChaos T F f := by
  obtain ⟨A,k⟩ := bounded
  obtain ⟨B,j⟩ := initial
  let M := max 1 (max A B)
  have d : C1Schwartz f (fun t => D t) := ⟨S,D,value,fun _ _ => rfl,diff,cont⟩
  have h : SmoothSolution γ M f (fun t => D t) :=
    ⟨d,range.1,range.2,le_max_left _ _,
      j.mono (fun _ h => h.trans ((le_max_right A B).trans (le_max_right _ _))),
      k.mono (fun _ h => h.mono fun _ z => z.trans ((le_max_left A B).trans (le_max_right _ _))),
      energy,equation,trace⟩
  exact Article.bounded_tests h ⟨p,meas,weak,fisher⟩ ⟨m,high,moment⟩ hT master

end KacLandau
end

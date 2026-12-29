import KacLandau.PairEstimate

/-!
# Kac's program for the Landau equation

Xuanrui Feng and Zhenfu Wang, arXiv:2506.14309v2, §1.3.

The initial density is `f 0`. Inputs are the reference solution of the Landau
equation, the unique bounded weak solutions of the master equations with tensor
initial data, and the two assumptions on the initial density. The estimates
needed at positive times and at the initial trace are proved in this library.

`main_results` gives all four conclusions at every time, including both endpoints.
The numbered statements below unfold the four limits.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {γ T : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
  (h : Reference γ f a) (sys : MasterFamily γ T (f 0) F)
  (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (hT : 0 < T)

include h sys info moment hT

/-- A strengthening of the main conclusions to the transfer of vanishing
bounded tests that may depend on all particles. -/
theorem contiguous_and_chaotic (t : ℝ) (ht : t ∈ Icc 0 T) :
    Contiguous (fun n => (F n t).prob) (f t).prob ∧ Chaos (fun n => F n t) (f t) :=
  (h.pair_estimate info moment hT).reduce h.lower h.upper h.toRegular
    (fun _ u => h.normal _ u.1) sys ht

/-- Theorem 1.1, Corollary 1.3, and Theorem 1.4, jointly. -/
theorem main_results : ∀ t ∈ Icc 0 T, Chaos (fun n => F n t) (f t) :=
  fun t ht => (contiguous_and_chaotic h sys info moment hT t ht).2

/-- Theorem 1.1. Weak propagation of chaos for the tensor tests in the paper. -/
theorem theorem_1_1 (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k)
    (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * ∏ i, φ (x i)) atTop (𝓝 0) :=
  (main_results h sys info moment hT t ht).weak k hk φ d c

/-- Corollary 1.3. Convergence for the quadratic Wasserstein distance. -/
theorem corollary_1_3 (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k)) atTop (𝓝 0) :=
  (main_results h sys info moment hT t ht).wasserstein k hk

/-- Theorem 1.4. Entropy per particle and strong convergence of every fixed marginal. -/
theorem theorem_1_4 (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => (F n t).entropy / n) atTop (𝓝 (f t).entropy) ∧
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n => ∫ x : Config k, |(F n t).marginal (f t) k x - (f t).tensor k x|)
        atTop (𝓝 0) := by
  have q := main_results h sys info moment hT t ht
  exact ⟨q.entropy,q.strong⟩

end KacLandau
end

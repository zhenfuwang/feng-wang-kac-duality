import KacLandau.HierarchyTraceVariational
import KacLandau.HierarchyTraceSeparation
import KacLandau.HierarchyTraceSigned

/-!
# Combining the signed terminal passage with the energy argument

The tested finite equations use time-independent product densities. A
representative continuous against those tests has a unique spatial trace
by Lebesgue differentiation. This recovers the zero terminal data needed
for all positive levels, without assuming a terminal pairing identity.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Duality

variable {γ T M B : ℝ} {f : Curve} {a : ScalarField} {k n : ℕ}
    {C : Levels} {φ : Velocity → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → ℕ} {W : ∀ j, ℝ → Test (Config (K j))}

def productPair (C : Levels) {n : ℕ} (g : Factors n) (t : ℝ) :=
  ∫ x, C n t x ∂(product g).prob

def ProductTests (γ T : ℝ) (f : Curve) (a : ScalarField) (K : ι → ℕ)
    (l : Filter ι) (W : ∀ j, ℝ → Test (Config (K j))) (B : ℝ) (k n : ℕ) (C : Levels) :=
  ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    ContinuousOn (productPair C g) (Icc 0 T) ∧
    ∃ z, IntervalIntegrable z volume 0 T ∧ SignedTests γ T f a K l W B k n (productPair C g) z

theorem ProductTests.trace (tests : ProductTests γ T f a K l W B k n C)
    (growth : Tendsto K l atTop) (pn : 0 < n) (p : 0 < T)
    (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (r : ∀ j, Represents γ T (observable k c bp bd (K j)) (W j))
    (i : LocallyIntegrable (C n T) volume) :
    C n T =ᵐ[law n (f T).prob] 0 := by
  have z : ProductZero (C n T) := by
    intro g j m
    obtain ⟨q,_,a',b⟩ := tests g j m
    have u := b.ramps growth pn h lo hi c bp bd r
    exact (u.pointwise p q a' (right_mem_Icc.mpr p.le)).trans version_end
  rw [← PDF.prob_tensor]
  exact ((f T).tensor n).ac.ae_le (z.ae_zero i)

/-- The original hierarchy route under integrated testing and spatial
regularity. No concentration or endpoint convergence is used. -/
theorem positive_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (p : 0 < T)
    (growth : Tendsto K l atTop) (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (r : ∀ j, Represents γ T (observable k c bp bd (K j)) (W j))
    (v : Integrated γ T f a C)
    (bound : ∃ A : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C n t ≤ A)
    (tests : ∀ n, 0 < n → ProductTests γ T f a K l W B k n C) :
    ∀ t ∈ Icc 0 T, ∀ n, 0 < n → C n t =ᵐ[law n (f t).prob] 0 := by
  have q := (h.reference moment).toRegular
  apply positive_levels h info moment p (v.balance q p) bound
  intro n pn
  refine (tests n pn).trace growth pn p q h.lower h.upper c bp bd r ?_
  obtain ⟨m,A,b⟩ := v.slices n T (right_mem_Icc.mpr p.le)
  exact locallyIntegrable_iff.mpr fun s hs =>
    (integrableOn_const hs.measure_lt_top.ne).mono' m.aestronglyMeasurable (ae_of_all _ b)

end KacLandau.Hierarchy.Trace
end

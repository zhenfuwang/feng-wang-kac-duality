import KacLandau.HierarchyConvergence
import KacLandau.HierarchyTraceLocal

/-!
# Closing the hierarchy with time-integrated tests

The hypotheses on a subsequential representative are integrated tests
and regularity as in Trace.Integrated. They include neither endpoint
convergence nor a pointwise energy derivative. In the compactness step
we retain the essential L² bound along with the convergence of tests.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Duality Compactness

variable {γ T M B A : ℝ} {f : Curve} {a : ScalarField} {k n : ℕ}
  {φ : Velocity → ℝ} {W : ∀ N, ℝ → Test (Config N)}

abbrev family (k : ℕ) (B : ℝ) (W : ∀ N, ℝ → Test (Config N)) : Family :=
  fun N t => signed k B (W N t)

abbrev period (T : ℝ) := (volume : Measure ℝ).restrict (Icc 0 T)

def Admissible (γ T : ℝ) (f : Curve) (a : ScalarField)
    (W : ∀ N, ℝ → Test (Config N)) (B A : ℝ) (k : ℕ) :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ v : Levels,
    (∀ n, ∀ᵐ t ∂period T, MemLp (v n t) 2 (law n (f t).prob) ∧
      levelEnergy f v n t ≤ A^2) →
    TestsLimit f T (family k B W) σ v →
    ∃ C : Levels, Integrated γ T f a C ∧
      (∀ n, ∀ᵐ t ∂period T, C n t =ᵐ[law n (f t).prob] v n t) ∧
      ∀ n, 0 < n → LocalTests γ T f a σ atTop (fun j => W (σ j)) B k n C

/-- In every positive level the full sequence converges on each mixed
test. The only compactness hypothesis on the finite profiles is the
joint measurability and bound in Cap. -/
theorem hierarchy_sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (p : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (r : ∀ N, Represents γ T (observable k c bp bd N) (W N))
    (cap : ∀ m N, Cap (period T) volume (lift f (Compactness.scaled f (family k B W) m N)) A)
    (tests : Admissible γ T f a W B A k) (pn : 0 < n)
    (g : ℝ → Config n → ℝ) (i : MixedTest (period T) volume (lift f g)) :
    Tendsto (fun N => ∫ t, Compactness.timePair f (Compactness.scaled f (family k B W) n N) g t ∂period T)
      atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,y⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,q,d⟩ := weighted (fun m l => Compactness.scaled f (family k B W) m (ψ l))
    (fun m l => cap m (ψ l))
  obtain ⟨C,u,eq,z⟩ := tests (ψ ∘ θ) (e.comp q) v (fun m => (d m).1)
    fun m w a' => ((d m).2 w a').2
  have b : ∃ D : ℝ, ∀ m, ∀ᵐ t ∂period T, levelEnergy f C m t ≤ D := by
    refine ⟨A^2,fun m => ?_⟩
    filter_upwards [(d m).1,eq m] with t ht et
    exact (integral_congr_ae (et.pow_const 2)).trans_le ht.2
  have reg := (h.reference moment).toRegular
  have zero := positive_levels h info moment p (u.balance reg p) b
    (fun m pm => (z m pm).trace (e.comp q).tendsto_atTop pm p reg h.lower h.upper c bp bd
      (fun j => r (ψ (θ j))) u)
  have a0 : (∫ t, Compactness.timePair f (v n) g t ∂period T) = 0 := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := period T)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,eq n] with t ht et
    unfold Compactness.timePair
    rw [← integral_zero (Config n) ℝ (μ := law n (f t).prob)]
    refine integral_congr_ae ?_
    filter_upwards [et.symm.trans (zero t ht n pn)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have a' := ((d n).2 g i).2
  rw [a0] at a'
  obtain ⟨l,hl⟩ := (a'.eventually_mem hs).exists
  exact y (θ l) hl

end KacLandau.Hierarchy.Trace
end

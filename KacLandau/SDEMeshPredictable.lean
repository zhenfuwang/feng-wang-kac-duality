import KacLandau.SDEMeshSimple
import KacLandau.SDEMeshClosed

/-! # Predictable increments for square-integrable observables -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


theorem gain_predictable {Y : Config n → E} (l : s ≤ t) (mY : Measurable Y)
    (d : MemLp (Y ∘ X s) 2 μ) :
    L.RepresentsGain I (flat X s t Y) (fun q => L.deltaSum I s t (Y (X s q.1)) q) := by
  let U := SimpleFunc.approxOn Y mY Set.univ 0 (mem_univ _)
  have c (x : Config n) : Tendsto (fun k => U k x) atTop (𝓝 (Y x)) :=
    SimpleFunc.tendsto_approxOn mY (mem_univ 0) (subset_closure (mem_univ _))
  have b := flat_mem (t := t) d
  refine L.gain_closed I (fun k => L.gain_simple I (U k) l) b ?_ ?_
  · rw [← integral_zero (μ := ν) (ℝ × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_)
      (((memLp_two_iff_integrable_sq_norm b.1).mp b).const_mul 9) ?_ ?_
    · have e : Measurable (flat X s t (U k)) :=
        (((U k).measurable.comp (m s).measurable).comp measurable_snd).indicator
          (measurableSet_Ioc.prod MeasurableSet.univ)
      exact (e.aestronglyMeasurable.sub b.1).norm.pow 2
    · intro k
      filter_upwards with u
      have z : ‖flat X s t (U k) u‖ ≤ ‖flat X s t Y u‖ + ‖flat X s t Y u‖ := by
        unfold flat
        by_cases h : u ∈ Ioc (s:ℝ) t ×ˢ (Set.univ : Set Ω)
        · simp only [indicator_of_mem h]
          exact SimpleFunc.norm_approxOn_zero_le mY (mem_univ _) _ k
        simp [indicator_of_notMem h]
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have w := (norm_sub_le (flat X s t (U k) u) (flat X s t Y u)).trans
        (add_le_add_left z _)
      exact (pow_le_pow_left₀ (norm_nonneg _) w 2).trans (by ring_nf; exact le_rfl)
    filter_upwards with u
    have p : Tendsto (fun k => flat X s t (U k) u) atTop (𝓝 (flat X s t Y u)) := by
      unfold flat
      by_cases h : u ∈ Ioc (s:ℝ) t ×ˢ (Set.univ : Set Ω)
      · simp only [indicator_of_mem h]
        exact c _
      simp [indicator_of_notMem h]
    simpa using (p.sub_const (flat X s t Y u)).norm.pow 2
  intro q
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp (c _)).mul_const _

end WienerIntegral
end KacLandau.SDE.Driver
end

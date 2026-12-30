import KacLandau.SDEMeshPulse

/-! # Simple coefficients at left endpoints -/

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


def flat (X : ℝ≥0 → Ω → Config n) (s t : ℝ≥0) (Y : Config n → E) :=
  (Ioc (s:ℝ) t ×ˢ (Set.univ : Set Ω)).indicator (fun z => Y (X s z.2))

theorem gain_simple (Y : SimpleFunc (Config n) E) (l : s ≤ t) :
    L.RepresentsGain I (flat X s t Y) (fun q => L.deltaSum I s t (Y (X s q.1)) q) := by
  let b (y : E) : MeasurableSet[Past X m s] ((Y ∘ X s) ⁻¹' {y}) :=
    (Filtration.stronglyAdapted_natural m s).measurable (Y.measurableSet_fiber y)
  refine L.gain_congr I (L.gain_sum I Y.range _ _
    (fun y => L.gain_rectangle I y l (b y))) ?_ ?_
  · intro u
    rw [Finset.sum_eq_single_of_mem (Y (X s u.2)) (SimpleFunc.mem_range.mpr (mem_range_self _))]
    · simp [flat,Set.indicator]
    intro y _ hy
    simp [hy.symm]
  intro q
  rw [Finset.sum_eq_single_of_mem (Y (X s q.1)) (SimpleFunc.mem_range.mpr (mem_range_self _))]
  · simp
  intro y _ hy
  simp [hy.symm]

theorem flat_mem {Y : Config n → E} (d : MemLp (Y ∘ X s) 2 μ) :
    MemLp (flat X s t Y) 2 ν := by
  rw [flat,memLp_indicator_iff_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact d.comp_snd _

end WienerIntegral
end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshRelations

/-! # Gains on predictable rectangles -/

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


theorem gain_pulse (c : Channel n) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    L.RepresentsGain I ((Ioc (s:ℝ) t ×ˢ B).indicator (fun _ => unitDir c))
    ((Prod.fst ⁻¹' B).indicator (fun z => L.candidate I c t z - L.candidate I c s z)) := by
  let u := (Past X m).le s _ b
  refine ⟨bar c s t u,?_,?_⟩
  · rw [← after_bar c l]
    let d := rectPulse c t (MeasurableSet.univ (α := Ω))
    unfold after
    filter_upwards [cut_ae _ (d.H μ),(d.vector_mem μ).coeFn_toLp] with z e f
    rw [e,Pulse.H]
    by_cases q : z ∈ Ioi (s:ℝ) ×ˢ B
    · rw [indicator_of_mem q,f]
      have y : (s:ℝ) < z.1 := q.1
      have p : 0 < z.1 := s.coe_nonneg.trans_lt y
      by_cases k : z.1 ≤ t <;> simp [Pulse.vector,Pulse.cell,d,rectPulse,y,p,k,q.2]
    · rw [indicator_of_notMem q,indicator_of_notMem (fun x => q ⟨x.1.1,x.2⟩)]
  rw [L.interval_locality I c l b]
  filter_upwards [cut_ae (measurable_fst u) (L.candidate I c t - L.candidate I c s),
    Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s)] with z e f
  rw [e]
  by_cases y : z ∈ Prod.fst ⁻¹' B
  · rw [indicator_of_mem y,indicator_of_mem y,f,Pi.sub_apply]
  rw [indicator_of_notMem y,indicator_of_notMem y]

def deltaSum (s t : ℝ≥0) (y : E) (q : Source n Ω) :=
  ∑ c, y c * (L.candidate I c t q - L.candidate I c s q)

theorem gain_rectangle (y : E) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    L.RepresentsGain I ((Ioc (s:ℝ) t ×ˢ B).indicator (fun _ => y))
    ((Prod.fst ⁻¹' B).indicator (L.deltaSum I s t y)) := by
  refine L.gain_congr I (L.gain_sum I Finset.univ _ _
    (fun c => L.gain_scale I (L.gain_pulse I c l b) (y c))) ?_ ?_
  · intro u
    by_cases h : u ∈ Ioc (s:ℝ) t ×ˢ B
    · simp only [indicator_of_mem h]
      ext c
      change EuclideanSpace.proj c (∑ j, y j • unitDir j) = _
      simp [map_sum,unitDir]
    simp [indicator_of_notMem h]
  intro q
  by_cases h : q ∈ Prod.fst ⁻¹' B
  · simp only [indicator_of_mem h,deltaSum]
  simp [indicator_of_notMem h]

end WienerIntegral
end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshOrdered

/-! # Reduction of the Itô expansion to the Brownian identification -/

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


variable {C T : ℝ} {W : Channel n → ℝ≥0 → Source n Ω → ℝ}

/-- Once the joint driving law is known, all the analytic fields in
`ItoExpansion` follow from the martingale system and the density bound. -/
theorem ito_of_driver (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (brownian : ∀ c, IsBrownianReal (W c) (source n μ))
    (independent : iIndepFun (fun c q t => W c t q) (source n μ))
    (adapted : ∀ c s t, 0 ≤ s → s ≤ t → t ≤ T →
      IndepFun (liftPath X s) (increment W c s t) (source n μ)) :
    ItoExpansion γ T (liftPath X) W (source n μ) := by
  have a : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  refine ⟨brownian,independent,adapted,?_,?_,?_,?_,?_⟩
  · exact ae_of_all _ fun q => ((A.cont q.1).comp continuous_real_toNNReal).continuousOn
  · exact fun t _ => ((m t.toNNReal).measurable.comp measurable_fst).aemeasurable
  · intro f d j c s _
    have b := (H.bound (row_meas γ d) (row_mem lo hi d j) s.toNNReal).1
    exact a.integrable_comp_of_integrable ((EuclideanSpace.proj c : E →L[ℝ] ℝ).integrable_comp
      (b.integrable (by norm_num)))
  · intro f d j t ht
    have y := A.drift d j t.toNNReal
    rw [Real.coe_toNNReal _ ht.1] at y
    exact ((MeasurePreserving.id _).prod a).integrable_comp_of_integrable y
  intro f d j t ht
  have r := L.compact_formula I H lo hi e d j t.toNNReal
  rwa [Real.coe_toNNReal _ ht.1] at r

end WienerIntegral
end KacLandau.SDE.Driver
end

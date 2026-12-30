import KacLandau.SDEDriverSystemOrdered

/-! # Scalar conditional moments for the Lévy characterization -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


structure Hyp (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (V : ℝ) : Prop where
  pos : 0 ≤ V
  adapted : StronglyAdapted ℱ X
  cont : ∀ᵐ q ∂μ, Continuous (fun t => X t q)
  square : ∀ t, MemLp (X t) 2 μ
  moments : ∀ s t : ℝ≥0, s ≤ t → ∀ B, MeasurableSet[ℱ s] B →
    (∫ q in B, X t q - X s q ∂μ) = 0 ∧
    (∫ q in B, (X t q - X s q) ^ 2 ∂μ) = μ.real B * (V * ((t:ℝ) - s))

def Moment (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) (D : Ω → ℝ) (r : ℝ) : Prop :=
  ∀ B, MeasurableSet[ℱ s] B → (∫ q in B, D q ∂μ) = μ.real B * r

variable {D : Ω → ℝ} {r : ℝ}

theorem weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ω → E}
    (d : Integrable D μ) (e : Moment μ ℱ s D r)
    (a : StronglyMeasurable[ℱ s] g) (b : Integrable (D • g) μ) :
    (∫ q, D q • g q ∂μ) = r • ∫ q, g q ∂μ := by
  have c : (fun _ => r) =ᵐ[μ] μ[D | ℱ s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) d
      (fun _ _ _ => (integrable_const _).integrableOn)
      (fun B j _ => by rw [setIntegral_const,e B j,smul_eq_mul]) stronglyMeasurable_const.aestronglyMeasurable
  rw [← integral_smul]
  change (∫ q, (D • g) q ∂μ) = _
  rw [← integral_condExp (ℱ.le s)]
  apply integral_congr_ae
  filter_upwards [condExp_smul_of_aestronglyMeasurable_right d b a.aestronglyMeasurable,c]
    with q p k
  rw [p,k]
  rfl

end KacLandau.SDE.Driver.Levy
end

import KacLandau.SDEJointAdapted

/-! # Including measurable null sets in the joint filtration -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

/-- Add null modifications of past events, keeping the original ambient measurable space. -/
def augment (F : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Filtration ℝ≥0 mΩ where
  seq s := {
    MeasurableSet' := fun B => MeasurableSet B ∧ ∃ C, MeasurableSet[F s] C ∧ B =ᵐ[μ] C
    measurableSet_empty := ⟨MeasurableSet.empty,∅,(F s).measurableSet_empty,EventuallyEq.rfl⟩
    measurableSet_compl := by
      rintro B ⟨b,C,c,e⟩
      exact ⟨b.compl,Cᶜ,c.compl,e.mono (fun _ h => congrArg Not h)⟩
    measurableSet_iUnion := by
      intro f h
      choose C c e using fun k => (h k).2
      refine ⟨MeasurableSet.iUnion (fun k => (h k).1),⋃ k, C k,MeasurableSet.iUnion c,?_⟩
      filter_upwards [ae_all_iff.mpr e] with q r
      apply propext
      simp only [mem_iUnion]
      exact exists_congr fun k => iff_of_eq (r k) }
  mono' := by
    rintro s t l B ⟨b,C,c,e⟩
    exact ⟨b,C,F.mono l _ c,e⟩
  le' := fun _ _ h => h.1

omit [IsProbabilityMeasure μ] in
theorem augment_le (F : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (s : ℝ≥0) :
    F s ≤ augment F μ s := fun B b => ⟨F.le s _ b,B,b,EventuallyEq.rfl⟩

omit [IsProbabilityMeasure μ] in
theorem augment_strong {F : Filtration ℝ≥0 mΩ} {s : ℝ≥0} {f : Ω → ℝ}
    (m : Measurable f) (h : AEStronglyMeasurable[F s] f μ) :
    StronglyMeasurable[augment F μ s] f := by
  obtain ⟨g,r,e⟩ := h
  exact (show Measurable[augment F μ s] f from fun B b =>
    ⟨m b,g ⁻¹' B,r.measurable b,e.preimage B⟩).stronglyMeasurable

end Terminal

open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

def joint (X : ℝ≥0 → Ω → Config n) (m : ∀ t, StronglyMeasurable (X t)) (μ : Measure Ω) :=
  augment (enlarged n (Past X m)) (source n μ)

omit [IsProbabilityMeasure μ] in
theorem joint_particles (X : ℝ≥0 → Ω → Config n) (m : ∀ t, StronglyMeasurable (X t))
    (μ : Measure Ω) (s : ℝ≥0) :
    Measurable[joint X m μ s] (fun z : Source n Ω => X s z.1) := by
  refine Measurable.le (augment_le (enlarged n (Past X m)) (source n μ) s) ?_
  have a := (Filtration.stronglyAdapted_natural m s).measurable
  let _ : MeasurableSpace Ω := Past X m s
  let _ : MeasurableSpace (Aux n) := past n s
  exact a.comp measurable_fst

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
    {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}
    (e : ∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ))
include e

theorem channel_adapted (p : ∀ c t, Measurable (Y c t)) (c : Channel n) :
    StronglyAdapted (joint X m μ) (Y c) := fun t =>
  augment_strong (p c t) ((L.joint_adapted I c t).congr (e c t).symm)

theorem channel_mem (c : Channel n) (s : ℝ≥0) : MemLp (Y c s) 2 (source n μ) :=
  (Lp.memLp _).ae_eq (e c s).symm

theorem channel_centered (c : Channel n) (l : s ≤ t) {D : Set (Source n Ω)}
    (b : MeasurableSet[joint X m μ s] D) :
    (∫ q in D, Y c t q - Y c s q ∂source n μ) = 0 := by
  obtain ⟨_,C,h,g⟩ := b
  rw [setIntegral_congr_set g]
  exact (integral_congr_ae (ae_restrict_of_ae ((e c t).sub (e c s)))).trans
    (L.joint_centered I c l h)

theorem channel_covariance (c d : Channel n) (l : s ≤ t) {D : Set (Source n Ω)}
    (b : MeasurableSet[joint X m μ s] D) :
    (∫ q in D, (Y c t q - Y c s q) * (Y d t q - Y d s q) ∂source n μ) =
      (source n μ).real D * (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫) := by
  obtain ⟨_,C,h,g⟩ := b
  rw [setIntegral_congr_set g,measureReal_congr g]
  exact (integral_congr_ae (ae_restrict_of_ae
    (((e c t).sub (e c s)).mul ((e d t).sub (e d s))))).trans (L.joint_covariance I c d l h)

end WienerIntegral
end KacLandau.SDE.Driver
end

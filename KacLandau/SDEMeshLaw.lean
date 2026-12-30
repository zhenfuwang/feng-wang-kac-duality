import KacLandau.SDEMeshCompact

/-! # Bounded marginals for the constructed system -/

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


open Approx

theorem capped_of_path {P : PDF Velocity} {M T : ℝ} {Q : ProbabilityMeasure (Trajectory n)}
    {F : ℝ → PDF (Config n)} {X : ℝ≥0 → Trajectory n → Config n}
    (b : 0 < M) (g : PathSolution γ T M P Q F)
    (m : ∀ t, StronglyMeasurable (X t))
    (r : ∀ t : ℝ≥0, HasLaw (fun z => X t z.1) (F t).prob
      (source n (Q : Measure (Trajectory n)))) :
    Capped X (Q : Measure (Trajectory n)) (M^n) := by
  refine ⟨pow_pos b _,fun s => ⟨F s,⟨(m s).measurable,?_⟩,g.cap s⟩⟩
  have h : MeasurePreserving Prod.fst (source n (Q : Measure (Trajectory n)))
      (Q : Measure (Trajectory n)) := measurePreserving_fst
  rw [← h.map_eq,Measure.map_map (m s).measurable measurable_fst]
  exact (r s).map_eq

end WienerIntegral
end KacLandau.SDE.Driver
end

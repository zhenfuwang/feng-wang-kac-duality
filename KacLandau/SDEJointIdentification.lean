import KacLandau.SDEMeshLevyCharacteristic
import KacLandau.SDEMeshVector
import KacLandau.SDEMeshGrid
import KacLandau.SDEJointReference

/-! # Brownian characterization of the completed channels in the joint filtration -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace WienerIntegral
open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

variable {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}
    (p : ∀ c t, Measurable (Y c t))
    (e : ∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ))
    (v : ∀ q c, Continuous (fun t => Y c t q))
include p e v

theorem characteristic : JointCF Y (joint X m μ) (source n μ) := by
  intro θ s t l B b
  have h := (L.scalar_hyp I e p v θ).characteristic l b
  simpa only [projected_sub] using h

/-- Every increment vector has the product Gaussian law and is independent of all
particle observations and driving channels up to its left endpoint. -/
theorem increments_law : ArrayLaw.IncrementsLaw Y (joint X m μ) (source n μ) :=
  ArrayLaw.of_cf (L.characteristic I p e v) (L.channel_adapted I e p)
    (fun i => (e i 0).trans (L.path_zero I i))

theorem brownian_channels :
    (∀ c, IsBrownianReal (Y c) (source n μ)) ∧
    iIndepFun (fun c q t => Y c t q) (source n μ) ∧
    ∀ c s t, 0 ≤ s → s ≤ t → IndepFun (liftPath X s) (increment Y c s t) (source n μ) := by
  have h := L.increments_law I p e v
  refine ⟨h.brownian (ae_of_all _ v),h.independent,fun c s t _ l => ?_⟩
  have d : IndepFun (liftPath X s) (ArrayLaw.delta Y s.toNNReal t.toNNReal) (source n μ) :=
    indep_of_indep_of_le_left (h.indep _ _ (Real.toNNReal_mono l))
      (joint_particles X m μ s.toNNReal).comap_le
  exact d.comp measurable_id (measurable_pi_apply c)

omit p e v in
theorem exists_joint_brownian (L : WienerIntegral n μ) (I : IntegralDecomposition A) :
    ∃ Y : Channel n → ℝ≥0 → Source n Ω → ℝ,
      (∀ c t, Measurable (Y c t)) ∧
      (∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ)) ∧
      (∀ q c, Continuous (fun t => Y c t q)) ∧
      ArrayLaw.IncrementsLaw Y (joint X m μ) (source n μ) ∧
      (∀ c, IsBrownianReal (Y c) (source n μ)) ∧
      iIndepFun (fun c q t => Y c t q) (source n μ) := by
  obtain ⟨Z,z,r,u⟩ := L.continuous_modification I
  obtain ⟨a,b,_⟩ := L.brownian_channels I z r u
  exact ⟨Z,z,r,u,L.increments_law I z r u,a,b⟩

end WienerIntegral
end KacLandau.SDE.Driver
end

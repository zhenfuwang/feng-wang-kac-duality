import KacLandau.SDEMeshConstruction
import KacLandau.SDEJointPathLaw

/-! # The antisymmetric three-dimensional Brownian array in the ordered SDE -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open ArrayLaw

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

/-- A single family in the ordered notation of Section 1.2. Independence is
between whole three-dimensional trajectories for distinct upper triangular
pairs. The future condition uses the entire signed array after a deterministic
time shift and the joint particle and noise filtration. -/
structure AntisymmetricBrownian (Z : Fin n → Fin n → ℝ≥0 → Ω → Velocity)
    (F : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop where
  adapted : ∀ i j, StronglyAdapted F (Z i j)
  continuous : ∀ q i j, Continuous (fun t => Z i j t q)
  origin : ∀ᵐ q ∂μ, ∀ i j, Z i j 0 q = 0
  diagonal : ∀ i t q, Z i i t q = 0
  skew : ∀ i j t q, Z j i t q = -Z i j t q
  coordinates : ∀ i j, i ≠ j →
    (∀ a, IsBrownianReal (fun t q => Z i j t q a) μ) ∧
    iIndepFun (fun a q t => Z i j t q a) μ
  independent : iIndepFun (fun e : ↥(edges n) => fun q t => Z e.1.1 e.1.2 t q) μ
  future : ∀ u, μ.map (futureArray Z u) = μ.map (wholeArray Z) ∧
    Indep (F u) (MeasurableSpace.comap (futureArray Z u) inferInstance) μ

namespace WienerIntegral

/-- The array used in the limits of the actual ordered stochastic sums has the
full Brownian properties, including independence from the joint past. -/
theorem MeshSolution.antisymmetric_brownian {L : WienerIntegral n μ}
    {I : IntegralDecomposition A} {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}
    (h : L.MeshSolution I Y) :
    AntisymmetricBrownian (pairArray Y) (joint X m μ) (source n μ) := by
  have w := L.increments_law I h.channel_meas h.channel_eq h.channel_cont
  have b := w.brownian (ae_of_all _ h.channel_cont)
  have r := w.independent
  exact ⟨pair_adapted w,h.pair_cont,h.start,pair_diagonal,h.skew,
    fun _ _ d => pair_components d b r,pairs_independent h.channel_meas r,array_future w⟩

end WienerIntegral
end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshSolution
import KacLandau.SDEJointIdentification
import KacLandau.SDEMeshInitial

/-! # Joint Brownian drivers, particle Itô expansions, and path laws -/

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


variable {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}

theorem joint_ito {C T : ℝ} (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (z : L.MeshSolution I Y) :
    ArrayLaw.IncrementsLaw Y (joint X m μ) (source n μ) ∧
    IndepFun (fun q => X 0 q.1) (ArrayLaw.view Y) (source n μ) ∧
    ItoExpansion γ T (liftPath X) Y (source n μ) := by
  have d := L.increments_law I z.channel_meas z.channel_eq z.channel_cont
  obtain ⟨b,r,a⟩ := L.brownian_channels I z.channel_meas z.channel_eq z.channel_cont
  exact ⟨d,indep_of_indep_of_le_left d.initial_indep (joint_particles X m μ 0).comap_le,
    L.ito_of_driver I H lo hi z.channel_eq b r (fun c s t hs st _ => a c s t hs st)⟩

end WienerIntegral
open WienerIntegral Approx

/-- The continuous particle process and its driving noise on one probability
space. The entire upper triangular driving array is independent of the
initial vector. Each future increment is independent of the joint past. -/
theorem exists_brownian_process {P : PDF Velocity} {M T : ℝ}
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n))
      (X : ℝ≥0 → Trajectory n → Config n) (m : ∀ t, StronglyMeasurable (X t))
      (A : MartingaleSystem γ X m (Q : Measure (Trajectory n)))
      (I : IntegralDecomposition A) (L : WienerIntegral n (Q : Measure (Trajectory n)))
      (Y : Channel n → ℝ≥0 → Source n (Trajectory n) → ℝ),
      let μ := (Q : Measure (Trajectory n))
      PathSolution γ T M P Q F ∧
      HasLaw (fun z => X 0 z.1) (law n P.prob) (source n μ) ∧
      (∀ t : ℝ≥0, HasLaw (fun z => X t z.1) (F t).prob (source n μ)) ∧
      (∀ q t, totals (X t q) = totals (X 0 q)) ∧
      L.MeshSolution I Y ∧ ArrayLaw.IncrementsLaw Y (joint X m μ) (source n μ) ∧
      IndepFun (fun q => X 0 q.1) (ArrayLaw.view Y) (source n μ) ∧
      ItoExpansion γ T (liftPath X) Y (source n μ) := by
  obtain ⟨Q,F,X,m,A,I,L,Y,g,y,r,z,H,e⟩ := exists_mesh_process lo hi p b h n
  exact ⟨Q,F,X,m,A,I,L,Y,g,y,r,z,e,L.joint_ito I H lo hi e⟩

end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshProcess
import KacLandau.SDEJointContinuous

/-! # Continuous drivers and convergent stochastic sums on the enlarged sample space -/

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


open MaxwellMolecules Approx

/-- Properties proved before identifying the joint driving law.
The limits are in probability at every fixed time. -/
structure MeshSolution (Y : Channel n → ℝ≥0 → Source n Ω → ℝ) : Prop where
  channel_meas : ∀ c t, Measurable (Y c t)
  channel_cont : ∀ q c, Continuous (fun t => Y c t q)
  channel_eq : ∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ)
  pair_meas : ∀ i j t, Measurable (pairArray Y i j t)
  pair_cont : ∀ q i j, Continuous (fun t => pairArray Y i j t q)
  pair_eq : ∀ i j t, pairArray Y i j t =ᵐ[source n μ] L.pairPath I i j t
  skew : ∀ i j t q, pairArray Y j i t q = -pairArray Y i j t q
  start : ∀ᵐ q ∂source n μ, ∀ i j, pairArray Y i j 0 q = 0
  compact : ∀ f : Config n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ t : ℝ≥0,
    Tendsto (fun k => eLpNorm (stochasticSum γ (liftPath X) Y f t k -
      compensated γ (liftPath X) f t) 2 (source n μ)) atTop (𝓝 0)
  tests : ∀ f : Config n → ℝ, ContDiff ℝ 2 f → ∀ t : ℝ≥0,
    TendstoInMeasure (source n μ) (stochasticSum γ (liftPath X) Y f t) atTop
      (compensated γ (liftPath X) f t)
  integrals_cont : ∀ᵐ q ∂source n μ, ∀ i a, Continuous (fun t => particleGain γ X i a t q)
  particles : ∀ i a (t : ℝ≥0), TendstoInMeasure (source n μ)
    (fun k q => ∑ l : Fin (k+1), √(2 / (n:ℝ)) * ∑ j, ∑ r,
      sigma γ (X (SDE.mesh k t l).toNNReal q.1 i - X (SDE.mesh k t l).toNNReal q.1 j) a r *
        (pairArray Y i j (SDE.mesh k t (l.val+1)).toNNReal q r -
          pairArray Y i j (SDE.mesh k t l).toNNReal q r)) atTop (particleGain γ X i a t)

theorem exists_mesh_solution {C : ℝ} (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) :
    ∃ Y, L.MeshSolution I Y := by
  obtain ⟨Y,w,e,c⟩ := L.continuous_modification I
  have j := L.array_modification I Y e
  refine ⟨Y,w,c,e,array_meas Y w,array_cont Y c,j,array_skew Y,?_,
    fun _ d b t => (L.compact_limit I H lo hi e d b t).2 2 le_rfl,
    fun _ d => L.unrestricted_limit I H lo hi e p d,particleGain_continuous A p,
    L.ordered_limit I H lo hi j p⟩
  filter_upwards [L.pairPath_start I,ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun k => j i k 0] with q a b
  exact fun i k => (b i k).trans (a i k)

end WienerIntegral
open WienerIntegral Approx

/-- Construction with the bounded product initial law, for all potentials
from Coulomb through hard spheres. No Itô expansion is an input. -/
theorem exists_mesh_process {P : PDF Velocity} {M T : ℝ}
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
      Capped X μ (M^n) ∧ L.MeshSolution I Y := by
  obtain ⟨Q,F,X,m,A,I,L,g,y,r,z,_,_⟩ := exists_completed_process lo hi p b h n
  have H := capped_of_path b g m r
  obtain ⟨Y,e⟩ := L.exists_mesh_solution I H lo hi z
  exact ⟨Q,F,X,m,A,I,L,Y,g,y,r,z,H,e⟩

end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshIto

/-! # Antisymmetric continuous versions of the completed channels -/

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


variable (Y : Channel n → ℝ≥0 → Source n Ω → ℝ)

def upperPart (t : ℝ≥0) (q : Source n Ω) : Increments n :=
  fun i j a => if h : (i,j) ∈ edges n then Y (⟨(i,j),h⟩,a) t q else 0

def pairArray (i j : Fin n) (t : ℝ≥0) (q : Source n Ω) : Velocity :=
  WithLp.toLp 2 (fun a => oriented (upperPart Y t q) i j a)

omit [MeasurableSpace Ω] in
theorem array_skew (i j : Fin n) (t : ℝ≥0) (q : Source n Ω) :
    pairArray Y j i t q = -pairArray Y i j t q := by
  ext a
  exact oriented_skew _ _ _ _

omit [MeasurableSpace Ω] in
theorem array_cont (c : ∀ q i, Continuous (fun t => Y i t q))
    (q : Source n Ω) (i j : Fin n) : Continuous (fun t => pairArray Y i j t q) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  unfold oriented upperPart
  split_ifs <;> first | exact continuous_const | exact c _ _ | exact (c _ _).neg

theorem array_meas (w : ∀ i t, Measurable (Y i t))
    (i j : Fin n) (t : ℝ≥0) : Measurable (pairArray Y i j t) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
  unfold oriented upperPart
  split_ifs <;> first | exact measurable_const | exact w _ _ | exact (w _ _).neg

theorem array_modification (e : ∀ i t, Y i t =ᵐ[source n μ] L.candidate I i t)
    (i j : Fin n) (t : ℝ≥0) :
    pairArray Y i j t =ᵐ[source n μ] L.pairPath I i j t := by
  filter_upwards [ae_all_iff.mpr fun c => e c t] with q d
  have a : upperPart Y t q = L.upperValues I t q := by
    funext k l r
    simp [upperPart,upperValues,d]
  simp only [pairArray,pairPath,ordered,a]

end WienerIntegral
end KacLandau.SDE.Driver
end

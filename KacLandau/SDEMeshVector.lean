import KacLandau.SDEMeshGaussian
import KacLandau.SDEJointGrid

/-! # The joint increment law and independence from the enlarged past -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.ArrayLaw
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
  {B : Set Ω} {s t : ℝ≥0}


theorem of_cf (c : JointCF Y F μ) (a : ∀ i, StronglyAdapted F (Y i))
    (b : ∀ i, Y i 0 =ᵐ[μ] 0) : IncrementsLaw Y F μ := by
  have y (i t) := ((a i t).mono (F.le t)).measurable
  have d (s t) : Measurable (delta Y s t) := Measurable.of_eval fun i => (y i t).sub (y i s)
  have j {s t} (l : s ≤ t) : μ.map (delta Y s t) = stepLaw n (t-s) := by
    simpa only [Measure.restrict_univ,measure_univ,one_smul] using
      restricted_law c l MeasurableSet.univ (d s t) (fun _ _ => rfl)
  refine ⟨a,b,fun s t l => ⟨(d s t).aemeasurable,j l⟩,?_⟩
  intro s t l
  rw [Indep_iff]
  intro A D h k
  obtain ⟨U,v,rfl⟩ := MeasurableSpace.measurableSet_comap.mp k
  have r := restricted_law c l h (d s t) (fun _ _ => rfl)
  rw [inter_comm,← Measure.restrict_apply ((d s t) v),← Measure.map_apply (d s t) v,
    r,Measure.smul_apply,smul_eq_mul,← Measure.map_apply (d s t) v,j l]

end KacLandau.SDE.Driver.ArrayLaw
end

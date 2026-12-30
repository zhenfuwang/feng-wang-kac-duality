import KacLandau.SDEJointReference

/-! # Independence of all driving paths from the initial data -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.ArrayLaw
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
  {B : Set Ω} {s t : ℝ≥0}


namespace IncrementsLaw
variable (a : IncrementsLaw Y F μ)
include a

/-- Conditioning on an initial event preserves the full vector increment law. -/
theorem initial_condition (b : MeasurableSet[F 0] B) (u : μ B ≠ 0) :
    IncrementsLaw Y F ((μ B)⁻¹ • μ.restrict B) := by
  have d := F.le 0 _ b
  have m {s t} (l : s ≤ t) {C : Set Ω}
      (k : MeasurableSet[MeasurableSpace.comap (delta Y s t) inferInstance] C) :
      ((μ B)⁻¹ • μ.restrict B) C = μ C := by
    have q := (Indep_iff _ _ _).mp (a.indep s t l) B C (F.mono (zero_le : 0 ≤ s) _ b) k
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' d,Set.inter_comm,q,
      ← mul_assoc,ENNReal.inv_mul_cancel u (measure_ne_top _ _),one_mul]
  refine ⟨a.adapted,?_,?_,?_⟩
  · intro i
    have h : Y i 0 =ᵐ[μ.restrict B] 0 := ae_restrict_of_ae (a.origin i)
    exact ae_iff.mpr (by rw [Measure.smul_apply,ae_iff.mp h,smul_zero])
  · intro s t l
    refine ⟨(a.delta_meas s t).aemeasurable,?_⟩
    rw [← (a.law s t l).map_eq]
    refine Measure.ext fun C v => ?_
    rw [Measure.map_apply (a.delta_meas _ _) v,Measure.map_apply (a.delta_meas _ _) v]
    exact m l (MeasurableSpace.measurableSet_comap.mpr ⟨C,v,rfl⟩)
  intro s t l
  rw [Indep_iff]
  intro A C h k
  have w := (Indep_iff _ _ _).mp (a.indep s t l) (A ∩ B) C
    (h.inter (F.mono (zero_le : 0 ≤ s) _ b)) k
  rw [m l k,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply' d,
    Measure.restrict_apply' d,Set.inter_right_comm,w,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem initial_indep :
    Indep (F 0) (MeasurableSpace.comap (view Y) inferInstance) μ := by
  rw [Indep_iff]
  intro B D b k
  by_cases h : μ B = 0
  · rw [h,zero_mul]
    exact measure_mono_null inter_subset_left h
  obtain ⟨C,c,rfl⟩ := MeasurableSpace.measurableSet_comap.mp k
  have : IsProbabilityMeasure ((μ B)⁻¹ • μ.restrict B) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩
  have e := (a.initial_condition b h).law_eq a
  have w := congrArg (fun ν => ν C) e
  change ((μ B)⁻¹ • μ.restrict B).map (view Y) C = μ.map (view Y) C at w
  rw [Measure.map_apply a.view_meas c,Measure.map_apply a.view_meas c,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (F.le 0 _ b),Set.inter_comm] at w
  rw [← w,← mul_assoc,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_mul]

end IncrementsLaw

end KacLandau.SDE.Driver.ArrayLaw
end

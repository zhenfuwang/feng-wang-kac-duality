import KacLandau.SDEJointClosure

/-! # Continuous modification of the observed noise integrals -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

open KacLandau.SDE.Approx

theorem observable_cont (A : MartingaleSystem γ X m μ) (a : Elementary n (Past X m)) :
    ∀ᵐ q ∂μ, Continuous (fun t => observableMartingale γ X a.f t q) := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => (A.drift a.smooth a.support k).prod_left_ae)]
    with q i
  refine (a.smooth.continuous.comp (A.cont q)).sub ?_
  let f := along X (generator γ n a.f) q
  change Continuous (fun t : ℝ≥0 => prim f t)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have j : IntegrableOn f (Ioc 0 ((k : ℝ≥0):ℝ)) := i k
  have c : ContinuousOn (prim f) (Icc 0 ((k : ℝ≥0):ℝ)) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr j)
  refine Tendsto.comp (c (t:ℝ) ⟨t.coe_nonneg,hk.le⟩) (tendsto_nhdsWithin_iff.mpr
    ⟨continuous_subtype_val.tendsto t,?_⟩)
  filter_upwards [gt_mem_nhds hk] with v hv
  exact ⟨v.coe_nonneg,hv.le⟩

def stoppedGain (γ : ℝ) (a : Elementary n (Past X m)) (t : ℝ≥0) :=
  a.B.indicator (observableMartingale γ X a.f (min t a.t) -
    observableMartingale γ X a.f (min t a.s))

theorem stopped_represents (A : MartingaleSystem γ X m μ) (a : Elementary n (Past X m)) :
    Represents (Past X m) (stoppedGain γ a) (A.target a) := by
  have M := A.mart a.smooth a.support
  refine ⟨fun t => ?_,?_,fun t => ((M.integrable _).sub (M.integrable _)).indicator a.meas,
    fun t B b => ?_⟩
  · rcases le_total a.s t with h|h
    · exact (((M.stronglyMeasurable _).measurable.le ((Past X m).mono (min_le_left _ _))).sub
        ((M.stronglyMeasurable _).measurable.le ((Past X m).mono (min_le_left _ _)))).indicator
          ((Past X m).mono h _ a.before)
    · simp only [stoppedGain,min_eq_left h,min_eq_left (h.trans a.st),sub_self,indicator_zero']
      exact measurable_const
  · filter_upwards [observable_cont A a] with q c
    by_cases h : q ∈ a.B
    · simp only [stoppedGain,indicator_of_mem h,Pi.sub_apply]
      exact (c.comp (continuous_id.min continuous_const)).sub
        (c.comp (continuous_id.min continuous_const))
    · simp only [stoppedGain,indicator_of_notMem h]
      exact continuous_const
  · rw [target,integral_congr_ae (ae_restrict_of_ae (A.gain_mem a).coeFn_toLp),
      stoppedGain,Elementary.gain,setIntegral_indicator a.meas,setIntegral_indicator a.meas,
      integral_sub' (M.integrable _).integrableOn (M.integrable _).integrableOn,
      integral_sub' (M.integrable _).integrableOn (M.integrable _).integrableOn]
    rcases le_total a.s t with h|h
    · rw [min_eq_right h]
      rcases le_total t a.t with l|l
      · rw [min_eq_left l,M.setIntegral_eq l (b.inter ((Past X m).mono h _ a.before))]
      · rw [min_eq_right l]
    · rw [min_eq_left h,min_eq_left (h.trans a.st),
        M.setIntegral_eq a.st (((Past X m).mono h _ b).inter a.before),sub_self,sub_self]

def before {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : NoiseSpace n μ →L[ℝ] W) (t : ℝ≥0) : NoiseSpace n μ →L[ℝ] W :=
  J - J.comp (after t MeasurableSet.univ)

omit [IsProbabilityMeasure μ] in
theorem before_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : NoiseSpace n μ →L[ℝ] W) (t : ℝ≥0) (x : NoiseSpace n μ) :
    before J t x = J x - J (after t MeasurableSet.univ x) := rfl

theorem observed_approx (I : IntegralDecomposition A) (a : Elementary n (Past X m)) :
    Approx (Past X m) (before I.integral) (A.source a) (A.target a) := by
  refine ⟨_,stopped_represents A a,fun t => ?_⟩
  rw [before_apply]
  rcases le_total t a.t with h|h
  · let b : MeasurableSet[Past X m t] (univ : Set Ω) := MeasurableSet.univ
    rw [after_source A a b h]
    filter_upwards [Lp.coeFn_sub (I.integral (A.source a)) (I.integral (A.source (trim a b h))),
      I.represents a,I.represents (trim a b h)] with q e f g
    rw [e,Pi.sub_apply,f,g]
    by_cases j : q ∈ a.B
    · simp only [stoppedGain,Elementary.gain,trim,mem_inter_iff,j,mem_univ,and_self,
        indicator_of_mem,Pi.sub_apply,min_eq_left h]
      rcases le_total t a.s with l|l
      · simp [min_eq_left l,max_eq_left l]
      · rw [min_eq_right l,max_eq_right l]
        ring
    · simp [stoppedGain,Elementary.gain,j,trim]
  · rw [after_zero A a _ h,map_zero,sub_zero]
    simpa only [stoppedGain,min_eq_right h,min_eq_right (a.st.trans h),Elementary.gain] using
      (I.represents a).symm

theorem observed (I : IntegralDecomposition A) (x : NoiseSpace n μ) :
    ContinuousVersion μ (fun t => before I.integral t x) ∧
    ∀ t, AEStronglyMeasurable[Past X m t] (before I.integral t x) μ ∧
      ∀ {B : Set Ω}, MeasurableSet[Past X m t] B →
        (∫ q in B, before I.integral t x q ∂μ) = ∫ q in B, I.integral x q ∂μ := by
  have r := graph_limit (observed_approx I) (I.graph x)
  have e (t) : before I.integral t (x-I.residual x) = before I.integral t x := by
    rw [map_sub,before_apply I.integral _ (I.residual x),
      ← commute_after I (show MeasurableSet[Past X m t] (univ : Set Ω) from MeasurableSet.univ),
      I.vanish,I.vanish,sub_zero,sub_zero]
  simpa only [e] using r

end Terminal
end KacLandau.SDE.Driver
end

import KacLandau.SDEJointContinuous

/-! # The future Wiener contribution depends only on future auxiliary increments -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

omit [IsProbabilityMeasure μ] in
theorem graph_meas {E G D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] {ι : Type*} {H : ι → E} {K : ι → G} {x : E} {y : G}
    {m : MeasurableSpace Ω} (b : m ≤ mΩ)
    (T : E →L[ℝ] Lp D 2 μ)
    (h : ∀ i, AEStronglyMeasurable[m] (T (H i)) μ)
    (g : (x,y) ∈ (Submodule.span ℝ (range (fun i => (H i,K i)))).topologicalClosure) :
    AEStronglyMeasurable[m] (T x) μ := by
  obtain ⟨u,k,l⟩ := mem_closure_iff_seq_limit.mp g
  have a (w : E × G) (hw : w ∈ Submodule.span ℝ (range (fun i => (H i,K i)))) :
      AEStronglyMeasurable[m] (T w.1) μ := by
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨i,rfl⟩ := hv; exact h i
    | zero =>
      rw [Prod.fst_zero,map_zero]
      exact (aestronglyMeasurable_zero).congr (Lp.coeFn_zero D 2 μ).symm
    | add _ _ _ _ u v =>
      rw [Prod.fst_add,map_add]
      exact (u.add v).congr (Lp.coeFn_add _ _).symm
    | smul r _ _ u =>
      rw [Prod.smul_fst,map_smul]
      exact (u.const_smul r).congr (Lp.coeFn_smul _ _).symm
  have f : Tendsto (fun i => T (u i).1) atTop (𝓝 (T x)) :=
    (T.continuous.tendsto _).comp l.fst_nhds
  exact (isClosed_aestronglyMeasurable (μ := μ) (p := 2) (F := D) b).mem_of_tendsto f (Eventually.of_forall fun i => a _ (k i))

namespace Noise
variable {n : ℕ}

abbrev late (n : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] (s : ℝ≥0) :=
  mΩ.prod (future n s)

omit [IsProbabilityMeasure μ] in
theorem late_sections {s : ℝ≥0} {G : Source n Ω → ℝ}
    (h : AEStronglyMeasurable[late n Ω s] G (source n μ)) :
    ∀ᵐ q ∂μ, AEStronglyMeasurable[future n s] (fun w => G (q,w)) (ν n) := by
  obtain ⟨g,a,e⟩ := h
  filter_upwards [Measure.ae_ae_of_ae_prod e] with q u
  refine ⟨fun w => g (q,w),?_,u⟩
  let _ : MeasurableSpace (Aux n) := future n s
  exact a.comp_measurable (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure μ] in
theorem lifted {s : ℝ≥0} (x : Lp ℝ 2 μ) :
    AEStronglyMeasurable[late n Ω s] (Pulse.lift μ x) (source n μ) := by
  refine ⟨fun w => x w.1,?_,Lp.coeFn_compMeasurePreserving _ measurePreserving_fst⟩
  let _ : MeasurableSpace (Aux n) := future n s
  exact (Lp.stronglyMeasurable _).comp_measurable measurable_fst

theorem after_sample (L : WienerIntegral n μ) (s : ℝ≥0) (a : Pulse n Ω) :
    AEStronglyMeasurable[late n Ω s]
      (L.J (after s MeasurableSet.univ (a.H μ))) (source n μ) := by
  have e : L.J (after s MeasurableSet.univ (a.H μ)) = a.K μ - (stop a s).K μ := by
    rw [← before_stop L,before_apply,← (L.pulse a).1,sub_sub_cancel]
  rw [e]
  refine ⟨a.sample - (stop a s).sample,?_,(Lp.coeFn_sub _ _).trans
    ((a.sample_mem μ).coeFn_toLp.sub ((stop a s).sample_mem μ).coeFn_toLp)⟩
  have k : a.sample - (stop a s).sample =
      (Prod.fst ⁻¹' a.B).indicator (fun w => remaining s (a.c,a.t) w.2) := by
    ext w
    by_cases j : w.1 ∈ a.B <;> simp [Pulse.sample,stop,remaining,elapsed,W,j]
  rw [k]
  let _ : MeasurableSpace (Aux n) := future n s
  exact (((remaining_meas s (a.c,a.t)).comp measurable_snd).indicator
    (measurable_fst a.meas)).stronglyMeasurable

theorem after_integral (L : WienerIntegral n μ) (s : ℝ≥0)
    {x : NoiseSpace n μ} (h : L.R x = 0) :
    AEStronglyMeasurable[late n Ω s]
      (L.J (after s MeasurableSet.univ x)) (source n μ) := by
  have g := L.graph x
  rw [h,sub_zero] at g
  have p : late n Ω s ≤ (inferInstance : MeasurableSpace (Source n Ω)) :=
    prod_mono le_rfl (future_le s)
  exact graph_meas (μ := source n μ) p (L.J.comp (after s MeasurableSet.univ))
    (after_sample L s) g

end Noise

end Terminal

namespace WienerIntegral
open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem increment_future (c : Channel n) (l : s ≤ t) :
    AEStronglyMeasurable[late n Ω s]
      (fun q => L.candidate I c t q - L.candidate I c s q) (source n μ) := by
  refine AEStronglyMeasurable.congr ?_ (Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s))
  let a := rectPulse c t (MeasurableSet.univ (α := Ω))
  have u : L.candidate I c t - L.candidate I c s =
      L.completed I (after s MeasurableSet.univ (a.H μ)) := by
    rw [show a = rectPulse c t MeasurableSet.univ from rfl,after_bar c l,bar,map_sub]
    rfl
  rw [u,completed_apply,commute_after I
    (show MeasurableSet[Past X m s] (univ : Set Ω) from MeasurableSet.univ)]
  exact ((lifted _).add (after_integral L s (L.residual_supported I a))).congr
    (Lp.coeFn_add _ _).symm

end WienerIntegral
end KacLandau.SDE.Driver
end

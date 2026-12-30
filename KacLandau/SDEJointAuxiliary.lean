import KacLandau.SDEJointProject

/-! # Continuous modification of the independent Wiener integral -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

namespace Noise

def stop (a : Pulse n Ω) (s : ℝ≥0) : Pulse n Ω := ⟨min a.t s,a.B,a.meas,a.c⟩

theorem before_stop (L : WienerIntegral n μ) (a : Pulse n Ω) (s : ℝ≥0) :
    before L.J s (a.H μ) = (stop a s).K μ := by
  have e : a.H μ - after s MeasurableSet.univ (a.H μ) = (stop a s).H μ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (a.H μ) (after s MeasurableSet.univ (a.H μ)),
      cut_ae (measurableSet_Ioi (a := (s:ℝ)) |>.prod MeasurableSet.univ) (a.H μ),
      (a.vector_mem μ).coeFn_toLp,((stop a s).vector_mem μ).coeFn_toLp] with z e f g h
    rw [e,Pi.sub_apply,after,f,Pulse.H,Pulse.H,g,h]
    by_cases j : z.1 ≤ s
    · rw [indicator_of_notMem (show z ∉ Ioi (s:ℝ) ×ˢ (univ : Set Ω) from
        fun m => m.1.not_ge j),sub_zero]
      by_cases x : z ∈ a.cell
      · rw [Pulse.vector,Pulse.vector,indicator_of_mem x,indicator_of_mem]
        · rfl
        · exact ⟨⟨x.1.1,le_min x.1.2 j⟩,x.2⟩
      · rw [Pulse.vector,Pulse.vector,indicator_of_notMem x,indicator_of_notMem]
        exact fun l => x ⟨⟨l.1.1,l.1.2.trans (min_le_left (a.t:ℝ) s)⟩,l.2⟩
    · rw [indicator_of_mem (show z ∈ Ioi (s:ℝ) ×ˢ (univ : Set Ω) from
        ⟨not_le.mp j,mem_univ _⟩),g,sub_self,Pulse.vector,indicator_of_notMem]
      exact fun l => j (l.1.2.trans (min_le_right (a.t:ℝ) s))
  rw [before_apply,← map_sub,e,(L.pulse _).1]

theorem diff_future (a : Pulse n Ω) (s : ℝ≥0) (q : Ω) :
    Measurable[future n s] (fun w => (a.sample - (stop a s).sample) (q,w)) := by
  by_cases h : q ∈ a.B
  · simpa only [Pulse.sample,Pi.sub_apply,indicator_of_mem (show (q,_) ∈ Prod.fst ⁻¹' a.B from h),
      stop,W,remaining,elapsed] using! remaining_meas s (a.c,a.t)
  · simp only [Pi.sub_apply,Pulse.sample,stop,mem_preimage,h,not_false_eq_true,
      indicator_of_notMem,sub_zero]
    exact measurable_const

theorem sample_approx (L : WienerIntegral n μ) (a : Pulse n Ω) :
    Approx (fixed n Ω) (before L.J) (a.H μ) (a.K μ) := by
  refine ⟨fun t => (stop a t).sample,⟨fun t => ?_,?_,fun t =>
    ((stop a t).sample_mem μ).integrable (by norm_num),fun t B b => ?_⟩,fun t => ?_⟩
  · let _ : MeasurableSpace (Aux n) := past n t
    exact ((elapsed_meas t (a.c,a.t)).comp measurable_snd).indicator (measurable_fst a.meas)
  · filter_upwards [(source_brownian μ a.c).cont] with q h
    by_cases j : q.1 ∈ a.B
    · simp only [Pulse.sample,stop,indicator_of_mem (show q ∈ Prod.fst ⁻¹' a.B from j)]
      exact h.comp (continuous_const.min continuous_id)
    · simp only [Pulse.sample,stop,indicator_of_notMem (show q ∉ Prod.fst ⁻¹' a.B from j)]
      exact continuous_const
  · have i := (a.sample_mem μ).integrable (by norm_num)
    have j := ((stop a t).sample_mem μ).integrable (by norm_num)
    have h := project b (i.sub j) (Eventually.of_forall fun q =>
      (diff_future a t q).stronglyMeasurable.aestronglyMeasurable)
    have z (q : Ω) : (∫ w, (a.sample - (stop a t).sample) (q,w) ∂ν n) = 0 := by
      by_cases y : q ∈ a.B
      · change (∫ w, a.sample (q,w) - (stop a t).sample (q,w) ∂ν n) = 0
        simp only [Pulse.sample,stop,indicator,mem_preimage,y,ite_true,W]
        have m := driver_brownian Wiener.brownian a.c
        rw [integral_sub (m.integrable_eval _) (m.integrable_eval _),
          m.integral_eval,m.integral_eval,sub_zero]
      · simp [Pulse.sample,stop,y]
    rw [integral_sub' i.integrableOn j.integrableOn] at h
    simp only [z,integral_zero,sub_eq_zero] at h
    rw [Pulse.K,integral_congr_ae (ae_restrict_of_ae (a.sample_mem μ).coeFn_toLp),h]
  · rw [before_stop]
    exact ((stop a t).sample_mem μ).coeFn_toLp.symm

theorem auxiliary (L : WienerIntegral n μ) {x : NoiseSpace n μ} (h : L.R x = 0) :
    ContinuousVersion (source n μ) (fun t => before L.J t x) ∧
    ∀ t, AEStronglyMeasurable[fixed n Ω t] (before L.J t x) (source n μ) ∧
      ∀ {B : Set (Source n Ω)}, MeasurableSet[fixed n Ω t] B →
        (∫ q in B, before L.J t x q ∂source n μ) = ∫ q in B, L.J x q ∂source n μ := by
  have g := L.graph x
  rw [h,sub_zero] at g
  exact graph_limit (sample_approx L) g

end Noise

end Terminal
end KacLandau.SDE.Driver
end

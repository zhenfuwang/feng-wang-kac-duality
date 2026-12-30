import KacLandau.SDEJointMoments

/-! # Pulling back the positive-time Wiener integral from a smaller particle space -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

namespace Noise
variable {n : ℕ} {s t : ℝ≥0}

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {f : Ω → D}

/-- The change of particle space does not touch the Wiener variables. -/
def pull (n : ℕ) (h : MeasurePreserving f μ ρ) :
    NoiseSpace n ρ →L[ℝ] NoiseSpace n μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ ((MeasurePreserving.id (volume : Measure ℝ)).prod h)).toContinuousLinearMap

omit [IsProbabilityMeasure ρ] in
theorem pull_ae (h : MeasurePreserving f μ ρ) (x : NoiseSpace n ρ) :
    (pull n h x : ℝ × Ω → _) =ᵐ[volume.prod μ] (fun z => x (z.1,f z.2)) :=
  Lp.coeFn_compMeasurePreserving x ((MeasurePreserving.id _).prod h)

def pre (h : MeasurePreserving f μ ρ) (a : Pulse n D) : Pulse n Ω :=
  ⟨a.t,f ⁻¹' a.B,h.measurable a.meas,a.c⟩

theorem pull_pulse (h : MeasurePreserving f μ ρ) (a : Pulse n D) :
    pull n h (a.H ρ) = (pre h a).H μ := by
  apply Lp.ext
  have k := ((MeasurePreserving.id (volume : Measure ℝ)).prod h).quasiMeasurePreserving
  filter_upwards [pull_ae h (a.H ρ),k.tendsto_ae.eventually (a.vector_mem ρ).coeFn_toLp,
      ((pre h a).vector_mem μ).coeFn_toLp] with z e b c
  change (a.vector_mem ρ).toLp _ (z.1,f z.2) = a.vector (z.1,f z.2) at b
  rw [e,Pulse.H,Pulse.H,b,c]
  by_cases y : (z.1,f z.2) ∈ a.cell
  · rw [Pulse.vector,Pulse.vector,indicator_of_mem y,indicator_of_mem (show z ∈ (pre h a).cell
      from ⟨y.1,y.2⟩)]
    rfl
  rw [Pulse.vector,Pulse.vector,indicator_of_notMem y,indicator_of_notMem]
  exact fun j => y ⟨j.1,j.2⟩

theorem positive_pulse (a : Pulse n Ω) :
    after 0 MeasurableSet.univ (a.H μ) = a.H μ := by
  apply Lp.ext
  unfold after
  filter_upwards [cut_ae _ (a.H μ),(a.vector_mem μ).coeFn_toLp] with z e b
  rw [e]
  by_cases p : z ∈ Ioi ((0:ℝ≥0):ℝ) ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem p]
  rw [indicator_of_notMem p,Pulse.H,b,Pulse.vector,indicator_of_notMem]
  exact fun j => p ⟨j.1.1,mem_univ _⟩

theorem positive_remainder (h : MeasurePreserving f μ ρ) (L : WienerIntegral n ρ)
    (x : NoiseSpace n ρ) :
    after 0 MeasurableSet.univ (pull n h (L.R x)) = 0 := by
  apply Lp.ext
  have k := ((MeasurePreserving.id (volume : Measure ℝ)).prod h).quasiMeasurePreserving
  have w := ae_all_iff.mpr fun i : ℕ => pulse_dense (L.remainder x) i
  unfold after
  filter_upwards [cut_ae _ (pull n h (L.R x)),pull_ae h (L.R x),k.tendsto_ae.eventually w,
    Lp.coeFn_zero (EuclideanSpace ℝ (Channel n)) 2 ((volume : Measure ℝ).prod μ)]
    with z a b c d
  rw [a,d,Pi.zero_apply]
  by_cases p : z ∈ Ioi ((0:ℝ≥0):ℝ) ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem p,b]
    obtain ⟨j,r⟩ := exists_nat_gt z.1
    exact c j ⟨p.1,by simpa using r.le⟩
  rw [indicator_of_notMem p]

theorem pull_adapted (L : WienerIntegral n μ) (h : MeasurePreserving f μ ρ)
    (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    (u : Measurable[F s] f) (x : NoiseSpace n ρ) :
    AEStronglyMeasurable[(F s).prod (past n s)]
      (before L.J s (after 0 MeasurableSet.univ (pull n h x))) (source n μ) := by
  obtain ⟨K⟩ := exists_wiener_integral n ρ
  let T := (before L.J s).comp ((after 0 MeasurableSet.univ).comp (pull n h))
  have d : (F s).prod (past n s) ≤ (inferInstance : MeasurableSpace (Source n Ω)) :=
    prod_mono (F.le s) (past_le s)
  have a (i : Pulse n D) :
      AEStronglyMeasurable[(F s).prod (past n s)] (T (i.H ρ)) (source n μ) := by
    unfold T
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pull_pulse,
      positive_pulse,before_stop]
    refine ⟨(stop (pre h i) s).sample,?_,((stop (pre h i) s).sample_mem μ).coeFn_toLp⟩
    let _ : MeasurableSpace Ω := F s
    let _ : MeasurableSpace (Aux n) := past n s
    exact (((elapsed_meas s (i.c,i.t)).comp measurable_snd).indicator
      (measurable_fst (u i.meas))).stronglyMeasurable
  have g := graph_meas d T a (K.graph x)
  unfold T at g
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_sub,map_sub,
    positive_remainder h K,sub_zero] at g
  exact g

end Noise

end Terminal
end KacLandau.SDE.Driver
end

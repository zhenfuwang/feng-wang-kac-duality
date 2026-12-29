import KacLandau.SDEDriverCut
/-! # Locality of the completed integral for events in the particle history -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

namespace Pulse
variable (μ) (a : Pulse n Ω) (b : MeasurableSet B)
def onEvent (a : Pulse n Ω) (b : MeasurableSet B) : Pulse n Ω :=
  ⟨a.t,a.B ∩ B,a.meas.inter b,a.c⟩

theorem on_H : cut (measurable_snd b) (a.H μ) = (a.onEvent b).H μ := by
  apply Lp.ext
  filter_upwards [cut_ae (measurable_snd b) (a.H μ),(a.vector_mem μ).coeFn_toLp,
    ((a.onEvent b).vector_mem μ).coeFn_toLp] with z e f g
  rw [e,H,H,g]
  by_cases h : z.2 ∈ B
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' B from h),f]
    by_cases y : z ∈ a.cell
    · rw [vector,vector,indicator_of_mem y,indicator_of_mem (show z ∈ (a.onEvent b).cell from ⟨y.1,y.2,h⟩)]; rfl
    · rw [vector,vector,indicator_of_notMem y,indicator_of_notMem (fun k => y ⟨k.1,k.2.1⟩)]
  · simp [vector,cell,onEvent,h]

theorem on_K : cut (measurable_fst b) (a.K μ) = (a.onEvent b).K μ := by
  apply Lp.ext
  filter_upwards [cut_ae (measurable_fst b) (a.K μ),(a.sample_mem μ).coeFn_toLp,
    ((a.onEvent b).sample_mem μ).coeFn_toLp] with z e f g
  rw [e,K,K,g]
  by_cases h : z.1 ∈ B
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' B from h),f]
    by_cases y : z.1 ∈ a.B <;> simp [sample,onEvent,h,y]
  · simp [sample,onEvent,h]

end Pulse

theorem WienerIntegral.locality (L : WienerIntegral n μ) (b : MeasurableSet B)
    (x : NoiseSpace n μ) :
    L.J (cut (measurable_snd b) x) = cut (measurable_fst b) (L.J x) := by
  let T : NoiseSpace n μ →L[ℝ] _ := cut (measurable_snd b)
  have h (a : Pulse n Ω) : L.R (T (a.H μ)) = 0 := by
    unfold T
    rw [Pulse.on_H μ a b,(L.pulse _).2]
  have q := commute L.covariance L.project L.vanish L.graph T (cut_adjoint _) h x
  have z : L.J (T (x - L.R x)) = cut (measurable_fst b) (L.J (x-L.R x)) := by
    refine closed_linear (L.J.comp T) ((cut (measurable_fst b)).comp L.J) ?_ (L.graph x)
    intro a
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,(L.pulse _).1,
      Pulse.on_K μ a b]
    unfold T
    rw [Pulse.on_H μ a b,(L.pulse _).1]
  rw [map_sub,map_sub,← q,L.vanish,sub_zero,map_sub,L.vanish,sub_zero] at z
  exact z

abbrev Past (X : ℝ≥0 → Ω → Config n) (m : ∀ t, StronglyMeasurable (X t)) :=
  Filtration.natural X m

def after (s : ℝ≥0) (b : MeasurableSet B) :
    NoiseSpace n μ →L[ℝ] NoiseSpace n μ :=
  cut (measurableSet_Ioi (a := (s:ℝ)) |>.prod b)

def trim (a : Elementary n (Past X m)) (b : MeasurableSet[Past X m s] B)
    (u : s ≤ a.t) : Elementary n (Past X m) :=
  ⟨max a.s s,a.t,max_le a.st u,a.B ∩ B,
    ((Past X m).mono (le_max_left _ _) _ a.before).inter
      ((Past X m).mono (le_max_right _ _) _ b),a.f,a.smooth,a.support⟩

theorem after_source (A : MartingaleSystem γ X m μ) (a : Elementary n (Past X m))
    (b : MeasurableSet[Past X m s] B) (u : s ≤ a.t) :
    after s ((Past X m).le s _ b) (A.source a) = A.source (trim a b u) := by
  apply Lp.ext
  unfold after
  filter_upwards [cut_ae _ (A.source a),(A.exposure_mem a).coeFn_toLp,
    (A.exposure_mem (trim a b u)).coeFn_toLp] with z e f g
  rw [e,MartingaleSystem.source,MartingaleSystem.source,g]
  let D := Ioi (s:ℝ) ×ˢ B
  have h : (trim a b u).cell = D ∩ a.cell := by
    ext p
    simp only [Elementary.cell,trim,D,mem_prod,mem_Ioc,mem_Ioi,mem_inter_iff,
      NNReal.coe_max,max_lt_iff]
    tauto
  change D.indicator _ z = _
  by_cases v : z ∈ D
  · rw [indicator_of_mem v,f]
    simp only [Elementary.exposure,h]
    by_cases w : z ∈ a.cell
    · rw [indicator_of_mem w,indicator_of_mem (show z ∈ D ∩ a.cell from ⟨v,w⟩)]; rfl
    · rw [indicator_of_notMem w,indicator_of_notMem (fun k => w k.2)]
  · rw [indicator_of_notMem v]
    simp only [Elementary.exposure,h]
    rw [indicator_of_notMem (fun k => v k.1)]
theorem after_zero (A : MartingaleSystem γ X m μ) (a : Elementary n (Past X m))
    (b : MeasurableSet B) (u : a.t ≤ s) :
    after s b (A.source a) = 0 := by
  apply Lp.ext
  unfold after
  filter_upwards [cut_ae _ (A.source a),(A.exposure_mem a).coeFn_toLp,
    Lp.coeFn_zero (EuclideanSpace ℝ (Channel n)) 2 ((volume : Measure ℝ).prod μ)] with z e f g
  rw [e,MartingaleSystem.source,g]
  by_cases v : z ∈ Ioi (s:ℝ) ×ˢ B
  · rw [indicator_of_mem v,f,Elementary.exposure,indicator_of_notMem]
    · rfl
    · exact fun h => v.1.not_ge (h.1.2.trans (show (a.t:ℝ) ≤ s from u))
  · rw [indicator_of_notMem v]; rfl

theorem commute_after (I : IntegralDecomposition A) (b : MeasurableSet[Past X m s] B)
    (x : NoiseSpace n μ) :
    I.residual (after s ((Past X m).le s _ b) x) =
      after s ((Past X m).le s _ b) (I.residual x) := by
  refine commute I.covariance I.project I.vanish I.graph _ (cut_adjoint _) ?_ x
  intro a
  change I.residual (after s ((Past X m).le s _ b) (A.source a)) = 0
  rcases le_total s a.t with u|u
  · rw [after_source A a b u,(I.elementary _).2]
  · rw [after_zero A a _ u,map_zero]

theorem locality_after (I : IntegralDecomposition A) (b : MeasurableSet[Past X m s] B)
    (x : NoiseSpace n μ) :
    I.integral (after s ((Past X m).le s _ b) x) =
      cut ((Past X m).le s _ b) (I.integral (after s MeasurableSet.univ x)) := by
  let c := (Past X m).le s _ b
  have bu : MeasurableSet[Past X m s] (univ : Set Ω) := MeasurableSet.univ
  have z : I.integral (after s c (x-I.residual x)) =
      cut c (I.integral (after s MeasurableSet.univ (x-I.residual x))) := by
    refine closed_linear (I.integral.comp (after s c))
      ((cut c).comp (I.integral.comp (after s MeasurableSet.univ))) ?_ (I.graph x)
    intro a
    simp only [ContinuousLinearMap.comp_apply]
    rcases le_total s a.t with u|u
    · rw [after_source A a b u,after_source A a bu u,(I.elementary _).1,(I.elementary _).1]
      apply Lp.ext
      filter_upwards [cut_ae c (A.target (trim a bu u)),(A.gain_mem (trim a b u)).coeFn_toLp,
        (A.gain_mem (trim a bu u)).coeFn_toLp] with q e f g
      rw [e,target,target,f]
      by_cases h : q ∈ B
      · rw [indicator_of_mem h,g]
        by_cases y : q ∈ a.B <;> simp [Elementary.gain,trim,h,y]
      · simp [Elementary.gain,trim,h]
    · rw [after_zero A a _ u,after_zero A a _ u,map_zero,map_zero]
  rw [map_sub,map_sub,← commute_after I b,I.vanish,sub_zero,map_sub,map_sub,
    ← commute_after I bu,I.vanish,sub_zero] at z
  exact z

end KacLandau.SDE.Driver
end

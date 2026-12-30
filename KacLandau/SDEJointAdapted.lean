import KacLandau.SDEJointRestriction

/-! # Adaptedness of the residual Wiener integral in the joint filtration -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

namespace Noise
variable {n : ℕ} {s t : ℝ≥0}

/-- A copy of the particle space carrying only the events known by time s. -/
def History (_F : Filtration ℝ≥0 mΩ) (_s : ℝ≥0) := Ω

instance (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : MeasurableSpace (History F s) := F s

def forget (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0) (q : Ω) : History F s := q

abbrev timePast (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :=
  (inferInstance : MeasurableSpace ℝ).prod (F s)

theorem on_past (L : WienerIntegral n μ) (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    (x : NoiseSpace n μ)
    (a : AEStronglyMeasurable[timePast F s] x ((volume : Measure ℝ).prod μ)) :
    AEStronglyMeasurable[enlarged n F s]
      (before L.J s (after 0 MeasurableSet.univ x)) (source n μ) := by
  let f := forget F s
  let ρ := μ.map f
  have u : Measurable[F s] f := fun _ b => b
  have h : MeasurePreserving f μ ρ := ⟨u.le (F.le s),rfl⟩
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  obtain ⟨g,j,e⟩ := a
  let v : ℝ × History F s → EuclideanSpace ℝ (Channel n) := g
  have m : StronglyMeasurable v := j
  have w := (MeasurePreserving.id (volume : Measure ℝ)).prod h
  have d : MemLp v 2 ((volume : Measure ℝ).prod ρ) := by
    rw [← w.map_eq]
    exact (memLp_map_measure_iff m.aestronglyMeasurable w.measurable.aemeasurable).mpr
      ((Lp.memLp x).ae_eq e)
  have r : x = pull n h (d.toLp v) := by
    apply Lp.ext
    filter_upwards [e,pull_ae h (d.toLp v),w.quasiMeasurePreserving.tendsto_ae.eventually
      d.coeFn_toLp] with z b c p
    exact b.trans (c.trans p).symm
  rw [r]
  exact pull_adapted L h F s u _

def early (s : ℝ≥0) : NoiseSpace n μ →L[ℝ] NoiseSpace n μ :=
  cut (measurableSet_Iic (a := (s:ℝ)) |>.prod MeasurableSet.univ)

omit [IsProbabilityMeasure μ] in
theorem early_eq (s : ℝ≥0) (x : NoiseSpace n μ) :
    early s x = x - after s MeasurableSet.univ x := by
  apply Lp.ext
  unfold early
  filter_upwards [cut_ae (measurableSet_Iic (a := (s:ℝ)) |>.prod MeasurableSet.univ) x,
    cut_ae (measurableSet_Ioi (a := (s:ℝ)) |>.prod MeasurableSet.univ) x,
    Lp.coeFn_sub x (after s MeasurableSet.univ x)] with z a b c
  rw [a,c,Pi.sub_apply,after,b]
  by_cases h : z.1 ≤ s
  · simp [h,h.not_gt]
  · simp [h,not_le.mp h]

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

theorem early_exposure (A : MartingaleSystem γ X m μ) (s : ℝ≥0)
    (a : Elementary n (Past X m)) :
    AEStronglyMeasurable[timePast (Past X m) s] (early s (A.source a)) (volume.prod μ) := by
  let F := Past X m
  let Y (u : ℝ) (q : Ω) := X (min u.toNNReal s) q
  have y (u) : Measurable[F s] (Y u) :=
    ((Filtration.stronglyAdapted_natural m _).mono (F.mono (min_le_right _ _))).measurable
  have g (q) : Continuous (fun u => Y u q) :=
    (A.cont q).comp (continuous_real_toNNReal.min continuous_const)
  have p := measurable_uncurry_of_continuous_of_measurable (u := Y) g y
  let B := Ioc (a.s:ℝ) (min (a.t:ℝ) s) ×ˢ a.B
  have b : MeasurableSet[timePast F s] B := by
    rcases le_total a.s s with l|l
    · exact @MeasurableSet.prod ℝ Ω _ (F s) _ _ measurableSet_Ioc (F.mono l _ a.before)
    · have u : min (a.t:ℝ) s ≤ a.s := (min_le_right _ _).trans (show (s:ℝ) ≤ a.s from l)
      simp [B,Ioc_eq_empty_of_le u]
  refine ⟨_,(((row_meas γ a.smooth).comp p).indicator b).stronglyMeasurable,?_⟩
  unfold early
  filter_upwards [cut_ae _ (A.source a),(A.exposure_mem a).coeFn_toLp] with z e h
  rw [e]
  by_cases l : z.1 ≤ s
  · rw [indicator_of_mem (show z ∈ Iic (s:ℝ) ×ˢ (univ : Set Ω) from ⟨l,mem_univ _⟩),
      MartingaleSystem.source,h,Elementary.exposure]
    have i : z ∈ B ↔ z ∈ a.cell := by simp [B,Elementary.cell,l]
    by_cases j : z ∈ a.cell
    · rw [indicator_of_mem j,indicator_of_mem (i.mpr j)]
      change _ = row γ a.f (X (min z.1.toNNReal s) z.2)
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr l)]
    · rw [indicator_of_notMem j,indicator_of_notMem (mt i.mp j)]
  · rw [indicator_of_notMem (show z ∉ Iic (s:ℝ) ×ˢ (univ : Set Ω) from fun m => l m.1),
      indicator_of_notMem (show z ∉ B from fun m => l (m.1.2.trans (min_le_right _ _)))]

theorem past_residual (I : IntegralDecomposition A) (c : Channel n) (s : ℝ≥0) :
    AEStronglyMeasurable[timePast (Past X m) s]
      (I.residual ((rectPulse c s MeasurableSet.univ).H μ)) (volume.prod μ) := by
  let a := rectPulse c s (MeasurableSet.univ (α := Ω))
  have b : timePast (Past X m) s ≤ (inferInstance : MeasurableSpace (ℝ × Ω)) :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono ((Past X m).le s))
  have h := graph_meas b (early s) (early_exposure A s) (I.graph (a.H μ))
  have z : after s MeasurableSet.univ (a.H μ) = 0 := by
    unfold a
    rw [after_bar c le_rfl,bar,sub_self]
  rw [early_eq,map_sub,← commute_after I (show MeasurableSet[Past X m s] (univ : Set Ω)
    from MeasurableSet.univ),z,map_zero,sub_zero,sub_zero] at h
  have d : AEStronglyMeasurable[timePast (Past X m) s] (a.H μ) (volume.prod μ) := by
    refine ⟨a.vector,?_,(a.vector_mem μ).coeFn_toLp⟩
    exact stronglyMeasurable_const.indicator
      (@MeasurableSet.prod ℝ Ω _ (Past X m s) _ _ measurableSet_Ioc MeasurableSet.univ)
  have r := d.sub h
  have y := r.congr (Lp.coeFn_sub (a.H μ) (a.H μ - I.residual (a.H μ))).symm
  rw [sub_sub_cancel] at y
  exact y

omit [IsProbabilityMeasure μ] in
theorem lift_adapted {F : Filtration ℝ≥0 mΩ} {s : ℝ≥0} {x : Lp ℝ 2 μ}
    (h : AEStronglyMeasurable[F s] x μ) :
    AEStronglyMeasurable[enlarged n F s] (Pulse.lift μ x) (source n μ) := by
  obtain ⟨g,m,e⟩ := h
  have q : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  have u : (Pulse.lift (n := n) μ x : Source n Ω → ℝ) =ᵐ[source n μ] (fun z => x z.1) :=
    Lp.coeFn_compMeasurePreserving _ q
  refine ⟨fun z => g z.1,?_,u.trans (q.quasiMeasurePreserving.tendsto_ae.eventually e)⟩
  let _ : MeasurableSpace Ω := F s
  let _ : MeasurableSpace (Aux n) := past n s
  exact m.comp_measurable measurable_fst

end Noise

end Terminal

namespace WienerIntegral
open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem joint_adapted (c : Channel n) (s : ℝ≥0) :
    AEStronglyMeasurable[enlarged n (Past X m) s] (L.candidate I c s) (source n μ) := by
  let a := rectPulse c s (MeasurableSet.univ (α := Ω))
  have o := ((observed I (a.H μ)).2 s).1
  have k := on_past L _ s _ (past_residual I c s)
  rw [← commute_after I (show MeasurableSet[Past X m 0] (univ : Set Ω)
    from MeasurableSet.univ),positive_pulse,(L.before_pulse I c (le_refl s)).2] at k
  unfold a at o
  rw [(L.before_pulse I c (le_refl s)).1] at o
  rw [candidate,completed_apply]
  exact ((lift_adapted o).add k).congr (Lp.coeFn_add _ _).symm

end WienerIntegral
end KacLandau.SDE.Driver
end

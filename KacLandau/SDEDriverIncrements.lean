import KacLandau.SDEDriverLocal

/-!
# Candidate driver increments and their conditional covariance

The completed operator acts on deterministic pulses to define one random
variable for each time and noise channel. On predictable rectangles the
same operator gives multiplication by the event indicator. The resulting
first and second moment identities refer to the original particle history.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

omit [IsProbabilityMeasure μ] in
theorem cut_lift (b : MeasurableSet B) (x : Lp ℝ 2 μ) :
    Pulse.lift (n := n) μ (cut b x) = cut (measurable_fst b) (Pulse.lift μ x) := by
  have a (y : Lp ℝ 2 μ) : (Pulse.lift (n := n) μ y : Source n Ω → ℝ) =ᵐ[source n μ]
      (fun q => y q.1) := Lp.coeFn_compMeasurePreserving _ measurePreserving_fst
  have q : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  apply Lp.ext
  filter_upwards [a (cut b x),a x,q.quasiMeasurePreserving.tendsto_ae.eventually (cut_ae b x),
    cut_ae (measurable_fst b) (Pulse.lift μ x)] with w e f g h
  change cut b x w.1 = _ at g
  rw [e,h,g]
  by_cases y : w.1 ∈ B <;> simp [y,f]

omit [IsProbabilityMeasure μ] in
theorem cut_after (b : MeasurableSet B) (x : NoiseSpace n μ) :
    after s b x = cut (measurable_snd b) (after s MeasurableSet.univ x) := by
  apply Lp.ext
  unfold after
  filter_upwards [cut_ae (measurableSet_Ioi.prod b) x,
    cut_ae (measurableSet_Ioi.prod MeasurableSet.univ) x,
    cut_ae (measurable_snd b) (after s MeasurableSet.univ x)] with w a d e
  rw [a]
  erw [e]
  by_cases y : w.2 ∈ B
  · rw [indicator_of_mem (show w ∈ Prod.snd ⁻¹' B from y)]
    unfold after
    rw [d]
    by_cases z : (s:ℝ) < w.1 <;> simp [z,y]
  · simp [y]

def rectPulse (c : Channel n) (t : ℝ≥0) (b : MeasurableSet B) : Pulse n Ω :=
  ⟨t,B,b,c⟩

def bar (c : Channel n) (s t : ℝ≥0) (b : MeasurableSet B) : NoiseSpace n μ :=
  (rectPulse c t b).H μ - (rectPulse c s b).H μ

theorem after_bar (c : Channel n) (l : s ≤ t) (b : MeasurableSet B) :
    after s b ((rectPulse c t (MeasurableSet.univ (α := Ω))).H μ) = bar c s t b := by
  apply Lp.ext
  let a : Pulse n Ω := rectPulse c t MeasurableSet.univ
  let u := rectPulse c t b
  let v := rectPulse c s b
  change (after s b (a.H μ) : ℝ × Ω → _) =ᵐ[_] (u.H μ - v.H μ : NoiseSpace n μ)
  unfold after
  filter_upwards [cut_ae _ (a.H μ),(a.vector_mem μ).coeFn_toLp,(u.vector_mem μ).coeFn_toLp,
    (v.vector_mem μ).coeFn_toLp,Lp.coeFn_sub (u.H μ) (v.H μ)] with w e f g h r
  rw [e,r,Pi.sub_apply,Pulse.H,Pulse.H,Pulse.H,g,h]
  by_cases i : w ∈ Ioi (s:ℝ) ×ˢ B
  · rw [indicator_of_mem i,f]
    have j : (s:ℝ) < w.1 := i.1
    have k : 0 < w.1 := s.coe_nonneg.trans_lt j
    by_cases z : w.1 ≤ t <;> simp [Pulse.vector,Pulse.cell,u,v,a,rectPulse,k,j.not_ge,z,i.2]
  rw [indicator_of_notMem i]
  by_cases y : w.2 ∈ B
  · have j : w.1 ≤ s := not_lt.mp fun h => i ⟨h,y⟩
    have k : w.1 ≤ t := j.trans (show (s:ℝ) ≤ t from l)
    by_cases z : 0 < w.1 <;> simp [Pulse.vector,Pulse.cell,u,v,rectPulse,y,j,k,z]
  · simp [Pulse.vector,Pulse.cell,u,v,rectPulse,y]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

def candidate (c : Channel n) (t : ℝ≥0) :=
  L.completed I ((rectPulse c t MeasurableSet.univ).H μ)

theorem interval_locality (c : Channel n) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    L.completed I (bar c s t ((Past X m).le s _ b)) =
      cut (measurable_fst ((Past X m).le s _ b)) (L.candidate I c t - L.candidate I c s) := by
  let a := (rectPulse c t (MeasurableSet.univ (α := Ω))).H μ
  have e : L.candidate I c t - L.candidate I c s =
      L.completed I (after s MeasurableSet.univ a) := by
    rw [after_bar c l,bar,map_sub]
    rfl
  rw [e,← after_bar c l,completed_apply,completed_apply,locality_after I b,
    cut_lift,commute_after I b,
    commute_after I (show MeasurableSet[Past X m s] (univ : Set Ω) from MeasurableSet.univ),
    cut_after ((Past X m).le s _ b),L.locality ((Past X m).le s _ b),map_add]

theorem conditional_inner (c d : Channel n) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    ⟪cut (measurable_fst ((Past X m).le s _ b)) (L.candidate I c t - L.candidate I c s),
      L.candidate I d t - L.candidate I d s⟫ = μ.real B *
        (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫) := by
  rw [← L.interval_locality I c l b,bar,map_sub,candidate,candidate,inner_sub_left,
    inner_sub_right,inner_sub_right]
  simp only [L.completed_covariance I,rectPulse,inter_univ,min_self,
    min_eq_left (show (s:ℝ) ≤ t from l),min_eq_right (show (s:ℝ) ≤ t from l)]
  ring

theorem conditional_covariance (c d : Channel n) (l : s ≤ t)
    (b : MeasurableSet[Past X m s] B) :
    (∫ q in Prod.fst ⁻¹' B, (L.candidate I c t q - L.candidate I c s q) *
      (L.candidate I d t q - L.candidate I d s q) ∂source n μ) =
      μ.real B * (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫) := by
  have a : MeasurableSet (Prod.fst ⁻¹' B : Set (Source n Ω)) :=
    measurable_fst ((Past X m).le s _ b)
  rw [← L.conditional_inner I c d l b,L2.inner_def,← integral_indicator a]
  apply integral_congr_ae
  filter_upwards [cut_ae a (L.candidate I c t - L.candidate I c s),
    Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s),
    Lp.coeFn_sub (L.candidate I d t) (L.candidate I d s)] with q e u v
  rw [e]
  by_cases h : q ∈ Prod.fst ⁻¹' B
  · rw [indicator_of_mem h,indicator_of_mem h,u,v,Pi.sub_apply,Pi.sub_apply,
      Real.inner_apply,mul_comm]
  · rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]

end WienerIntegral
end KacLandau.SDE.Driver
end

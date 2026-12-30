import KacLandau.HierarchyPhysicalProbeTime

/-! # Measurability of the test and its product-rule time derivative -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

theorem joint_rate (h : Regular f a) (n : ℕ) :
    Rows.Joint (fun t => tensorDot n (f t).val (a t)) := by
  have p := Rows.joint_pdf h
  have d := Rows.joint_of_cont (H := a) h.dt.time (fun r hr => (h.dt.space r hr).measurable)
  unfold Rows.Joint tensorDot at *
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ ?_
  · exact Finset.measurable_fun_prod _ fun j _ =>
      p.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact d.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_test (h : Regular f a) (k n : ℕ) (s b : ℝ) :
    Rows.Joint (fun t (x : Config n) => densityTest f k s b (t,x)) := by
  have q := Rows.joint_tensor h n
  have m : Measurable (fun z : ℝ × Config n => (posTime z.1 : ℝ)) :=
    measurable_subtype_coe.comp (posTime_meas.comp measurable_fst)
  exact ((((ramp_lip s b).continuous.measurable.comp m).mul
    ((cutoff_smooth k).continuous.measurable.comp measurable_snd))).mul q

theorem measurable_time (h : Regular f a) (k n : ℕ) (s b : ℝ) :
    Rows.Joint (fun t (x : Config n) => densityTime f a k s b (t,x)) := by
  have m : Measurable (fun z : ℝ × Config n => (posTime z.1 : ℝ)) :=
    measurable_subtype_coe.comp (posTime_meas.comp measurable_fst)
  have w : Measurable (window s b) := measurable_const.indicator measurableSet_Ioc
  have c : Measurable (fun z : ℝ × Config n => cutoff k z.2) :=
    (cutoff_smooth k).continuous.measurable.comp measurable_snd
  exact (((w.comp m).mul c).mul (Rows.joint_tensor h n)).add
    ((((ramp_lip s b).continuous.measurable.comp m).mul c).mul (joint_rate h n))

theorem on_shell {Y : ℝ → Config n → ℝ} {C : ℝ} (hs : 0 < s)
    (m : Rows.Joint Y) (early : ∀ t, t ≤ s → ∀ x, Y t x = 0)
    (away : ∀ t x, x ∉ tsupport (cutoff k) → Y t x = 0)
    (b : ∀ t ∈ Icc s T, ∀ x, ‖Y t x‖ ≤ C) :
    MemLp (Function.uncurry Y) 2 (space n T) := by
  let S : Set (ℝ × Config n) := Ioc s T ×ˢ tsupport (cutoff k)
  have d : MeasurableSet S := measurableSet_Ioc.prod (isClosed_tsupport _).measurableSet
  have e : space n T S ≠ ⊤ := by
    unfold S space
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (cutoff_compact k).measure_lt_top.ne
  have y : Measurable (Function.uncurry Y) := by
    have u : Function.uncurry Y =
        ((Prod.fst : ℝ × Config n → ℝ) ⁻¹' Ioi 0).indicator
          (fun z => Y (posTime z.1) z.2) := by
      funext z
      by_cases p : 0 < z.1
      · rw [indicator_of_mem (show z ∈ (Prod.fst : ℝ × Config n → ℝ) ⁻¹' Ioi 0 from p),
          posTime_eq p]
        rfl
      rw [indicator_of_notMem (show z ∉ (Prod.fst : ℝ × Config n → ℝ) ⁻¹' Ioi 0 from p)]
      exact early _ ((le_of_not_gt p).trans hs.le) _
    rw [u]
    exact Measurable.indicator m (measurableSet_Ioi.preimage measurable_fst)
  refine (memLp_indicator_const 2 d C (.inr e)).mono' y.aestronglyMeasurable ?_
  have t0 : ∀ᵐ z ∂space n T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [t0] with z a
  by_cases p : z ∈ S
  · rw [indicator_of_mem p]
    exact b _ ⟨p.1.1.le,p.1.2⟩ _
  rw [indicator_of_notMem p]
  change ‖Y z.1 z.2‖ ≤ 0
  by_cases u : s < z.1
  · rw [away _ _ (fun k => p ⟨⟨u,a.2⟩,k⟩),norm_zero]
  rw [early _ (le_of_not_gt u),norm_zero]

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

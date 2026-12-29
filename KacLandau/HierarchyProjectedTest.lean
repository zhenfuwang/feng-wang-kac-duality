import KacLandau.HierarchyProjection

/-! # Conditional averaging preserves the space-time test class -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Compactness
variable {R : ℕ} {f : Curve} {T : ℝ} {a : ScalarField} {J : ℝ → Config R → ℝ}

def Joint {X : Type*} [MeasurableSpace X] (H : ℝ → X → ℝ) : Prop :=
  Measurable (fun z : ℝ × X => H (posTime z.1) z.2)

theorem joint_of_cont {X : Type*} [MeasurableSpace X] {H : ℝ → X → ℝ}
    (c : ∀ t, 0 < t → ∀ x, ContinuousAt (fun s => H s x) t)
    (m : ∀ t, 0 < t → Measurable (H t)) : Joint H := by
  have b := measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Ioi (0:ℝ) => H t)
    (fun x => continuous_iff_continuousAt.mpr fun t =>
      (c t t.property x).comp continuous_subtype_val.continuousAt)
    (fun t => m t t.property)
  exact b.comp ((posTime_meas.comp measurable_fst).prodMk measurable_snd)

theorem Joint.at_time {X : Type*} [MeasurableSpace X] {H : ℝ → X → ℝ} (h : Joint H)
    {t : ℝ} (ht : 0 < t) : Measurable (H t) := by
  unfold Joint at h
  simpa only [Function.comp_def,id_eq,posTime_eq ht] using
    h.comp (measurable_const (a := t) |>.prodMk (measurable_id (α := X)))

theorem joint_tensor (h : Regular f a) (n : ℕ) : Joint (fun t => ((f t).tensor n).val) := by
  have d := joint_of_cont (H := fun t => (f t).val) h.rap.time (fun _ _ => (f _).meas)
  unfold Joint at *
  simp only [PDF.tensor_apply]
  exact Finset.measurable_fun_prod _ fun i _ =>
    d.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

def avg (f : Curve) (u : Labels R) (J : ℝ → Config R → ℝ) (t : ℝ) :=
  project (f t).prob u (J t)

theorem joint_avg (h : Regular f a) (u : Labels R) (m : Joint J) :
    Joint (avg f u J) := by
  have b := joint_tensor h R
  unfold Joint at *
  let H (z : (ℝ × Config u.card) × Config R) :=
    ((f (posTime z.1.1)).tensor R) z.2 * J (posTime z.1.1) (fill u z.1.2 z.2)
  have y : Measurable H := by
    exact (b.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((fill_meas u).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  simp only [avg,project,← PDF.prob_tensor,PDF.expect]
  exact y.stronglyMeasurable.integral_prod_right'.measurable

structure Square (f : Curve) (T : ℝ) (J : ℝ → Config R → ℝ) : Prop where
  meas : Joint J
  spatial : ∀ᵐ t ∂volume.restrict (Ioc 0 T), MemLp (J t) 2 (law R (f t).prob)
  time : IntegrableOn (fun t => ∫ x, J t x ^ 2 ∂law R (f t).prob) (Ioc 0 T)

theorem lift_meas (h : Regular f a) (m : Joint J) :
    AEStronglyMeasurable (lift f J) ((volume.restrict (Ioc 0 T)).prod volume) := by
  have d := joint_tensor h R
  unfold Joint at *
  apply (d.sqrt.mul m).aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := T)))] with z hz
  simp only [Pi.mul_apply,posTime_eq hz.1,lift]

theorem Square.avg (b : Square f T J) (h : Regular f a) (u : Labels R) :
    Square f T (Rows.avg f u J) := by
  have m := joint_avg h u b.meas
  refine ⟨m,b.spatial.mono fun _ ht => (project_l2 u ht).1,?_⟩
  have j := mass_meas (lift_meas (T := T) h m)
  rw [show mass volume (lift f (Rows.avg f u J)) = _ from
    funext (lift_mass f (Rows.avg f u J))] at j
  exact b.time.mono_nonneg j (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    (b.spatial.mono fun _ ht => (project_l2 u ht).2)

theorem Square.mixed (b : Square f T J) (h : Regular f a) :
    MixedTest (volume.restrict (Icc 0 T)) volume (lift f J) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine ⟨lift_meas h b.meas,?_,?_⟩
  · filter_upwards [b.spatial,ae_restrict_mem measurableSet_Ioc] with t ht e
    exact lift_slice f J t (b.meas.at_time e.1) ht
  simp_rw [lift_mass]
  have k : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine (k.fun_add b.time).mono_nonneg b.time.aemeasurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun t => ?_)
  have p : 0 ≤ ∫ x, J t x ^ 2 ∂law R (f t).prob := integral_nonneg fun _ => sq_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

end KacLandau.Hierarchy.Rows
end

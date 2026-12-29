import KacLandau.HierarchyStrongProfile
import KacLandau.HierarchyFourteen

/-! # Joint measurability of the actual scaled correlations -/

noncomputable section
open Filter MeasureTheory Set
namespace KacLandau.Hierarchy.Version
open Rows Compactness Cluster Duality
variable {f : Curve} {a : ScalarField} {T B : ℝ} {N : ℕ}

theorem joint_marginal (h : Regular f a) (k : ℕ) (B : ℝ)
    {W : ℝ → Test (Config N)} (m : Measurable (fun z : ℝ × Config N => W (min z.1 T) z.2))
    (s : Labels N) :
    Joint (fun t => marginal (f t).prob (signed k B (W (min t T))) s) := by
  have b := joint_tensor h N
  unfold Joint at *
  let H (z : (ℝ × Config N) × Config N) :=
    ((f (posTime z.1.1)).tensor N) z.2 * signed k B (W (min (posTime z.1.1) T)) (splice s z.1.2 z.2)
  have y : Measurable H := by
    have z : Measurable (fun u : (ℝ × Config N) × Config N => splice s u.1.2 u.2) :=
      (mp_splice (f 0).prob s).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (b.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_const.mul (m.comp ((measurable_subtype_coe.comp
        (posTime_meas.comp (measurable_fst.comp measurable_fst))).prodMk z))).sub measurable_const)
  simp only [marginal,← PDF.prob_tensor,PDF.expect]
  exact y.stronglyMeasurable.integral_prod_right'.measurable

theorem joint_scaled (h : Regular f a) (k : ℕ) (B : ℝ) (n N : ℕ)
    {W : ∀ j, ℝ → Test (Config j)} (m : Measurable (fun z : ℝ × Config N => W N (min z.1 T) z.2)) :
    Joint (Compactness.scaled f (physical k B (fun j t => W j (min t T))) n N) := by
  unfold Joint
  by_cases p : n ≤ N
  · have ext : Measurable (Compactness.extend (n := n) N) := by
      refine Measurable.of_eval fun i => ?_
      by_cases e : i.val < n
      · simpa only [Compactness.extend,e,↓reduceDIte] using
          (measurable_pi_apply (X := fun _ : Fin n => Velocity) ⟨i.val,e⟩)
      simp only [Compactness.extend,e,↓reduceDIte]
      exact measurable_const
    simp only [Compactness.scaled,physical,projected,dite_eq_left p,cumulant,contrast]
    apply Measurable.mul measurable_const
    refine Finset.measurable_fun_sum _ fun u _ => ?_
    apply Measurable.mul measurable_const
    have a' := joint_marginal h k B m u
    unfold Joint at a'
    have am : Measurable (fun z : ℝ × Config n =>
        (z.1,Compactness.extend N z.2)) := measurable_fst.prodMk (ext.comp measurable_snd)
    have e := a'.comp am
    simp only [Function.comp_def] at e
    exact e
  simp [Compactness.scaled,projected,p]

theorem lift_scaled (h : Regular f a) (k : ℕ) (B : ℝ) (n N : ℕ)
    {W : ∀ j, ℝ → Test (Config j)} (m : Measurable (fun z : ℝ × Config N => W N (min z.1 T) z.2)) :
    AEStronglyMeasurable (lift f (Compactness.scaled f (physical k B W) n N))
      ((volume.restrict (Icc 0 T)).prod volume) := by
  have j := lift_meas (T := T) h (joint_scaled h k B n N (W := W) m)
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at j
  apply j.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := T)))] with z hz
  simp only [lift,Compactness.scaled,physical,min_eq_left hz.2]

end KacLandau.Hierarchy.Version
end

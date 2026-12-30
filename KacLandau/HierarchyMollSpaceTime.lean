import KacLandau.HierarchyMollStrong

/-! # Strong convergence in space and time for all measurable L² inputs -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Compactness

variable {n : ℕ} {T : ℝ} {D : ℝ × Config n → ℝ}

structure Strong {X : Type} [MeasurableSpace X] (μ : Measure X) (u : ℕ → X → ℝ)
    (v : X → ℝ) : Prop where
  lp : ∀ m, MemLp (u m) 2 μ
  limit : MemLp v 2 μ
  tendsto : Tendsto (fun m => ∫ x, (u m x - v x)^2 ∂μ) atTop (𝓝 0)

def regularize (D : ℝ × Config n → ℝ) (m : ℕ) (z : ℝ × Config n) :=
  mollify m (fun x => D (z.1,x)) z.2

theorem regularize_meas (d : Measurable D) (m : ℕ) : Measurable (regularize D m) := by
  let R (z : ℝ × Config n) (y : Config n) := D (z.1,y) * kernel m (z.2-y)
  have b := (kernel_smooth (n := n) m).continuous
  have c : Measurable (Function.uncurry R) :=
    (d.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (b.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact c.stronglyMeasurable.integral_prod_right.measurable

theorem regularize_lp (d : Measurable D) (h : MemLp D 2 (space n T)) (m : ℕ) :
    MemLp (regularize D m) 2 (space n T) := by
  have r := (regularize_meas d m).aestronglyMeasurable (μ := space n T)
  apply (memLp_two_iff_integrable_sq r).mpr
  have c := (r.aemeasurable.pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff c).mpr ⟨?_,?_⟩
  · filter_upwards [slices_l2 h] with t ht
    exact (smooth_contraction m ht).1.integrable_sq
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine h.integrable_sq.integral_prod_left.mono_nonneg
    c.integral_prod_right' (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [slices_l2 h] with t ht
  exact (smooth_contraction m ht).2

theorem regularize_strong (d : Measurable D) (h : MemLp D 2 (space n T)) :
    Strong (space n T) (regularize D) D := by
  have p := regularize_lp d h
  refine ⟨p,h,?_⟩
  let H (m : ℕ) (t : ℝ) := ∫ x, (regularize D m (t,x) - D (t,x))^2
  have y (m : ℕ) : Integrable (fun z => (regularize D m z - D z)^2) (space n T) :=
    ((p m).sub h).integrable_sq
  have r : Tendsto (fun m => ∫ t, H m t ∂times T) atTop (𝓝 (∫ _t, (0:ℝ) ∂times T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => 4 * square (fun x => D (t,x)))
      (fun m => (y m).integral_prod_left.aestronglyMeasurable)
      (h.integrable_sq.integral_prod_left.const_mul _) ?_ ?_
    · intro m
      filter_upwards [slices_l2 h] with t ht
      have b := smooth_contraction m ht
      rw [Real.norm_of_nonneg (show 0 ≤ H m t from integral_nonneg fun _ => sq_nonneg _)]
      exact (square_sub b.1 ht).trans (by linarith only [b.2])
    filter_upwards [slices_l2 h] with t ht
    simpa only [square,Pi.sub_apply,H,regularize] using strong_sq ht
  rw [integral_zero] at r
  exact r.congr fun m => (integral_prod _ (y m)).symm

theorem Field.strong (p : Field T (fun t x => D (t,x))) :
    Strong (space n T) (fun m => smoothed m (fun t x => D (t,x))) D :=
  regularize_strong p.joint p.lp

theorem swap_ae {P : ℝ × Config n → Prop} (m : MeasurableSet {z | P z})
    (h : ∀ᵐ x, ∀ᵐ t ∂times T, P (t,x)) :
    ∀ᵐ z ∂space n T, P z := by
  have g : ∀ᵐ z ∂(volume : Measure (Config n)).prod (times T), P z.swap :=
    (Measure.ae_prod_iff_ae_ae (m.preimage measurable_swap)).mpr h
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae g

end KacLandau.Hierarchy.Bridge.Moll
end

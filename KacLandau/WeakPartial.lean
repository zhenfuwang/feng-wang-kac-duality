import KacLandau.CompactTest

/-! # Integration by parts against weak derivatives -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KacLandau

/-- The distributional partial derivative, tested against compactly supported C¹ functions. -/
def WeakPartial (i : Axis) (f g : Velocity → ℝ) : Prop :=
  ∀ φ : Velocity → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ v, f v * dx i φ v) = -∫ v, g v * φ v

variable {f g φ : Velocity → ℝ} {i : Axis}

theorem Rapid.right_int (a : Rapid φ) (k : Integrable f) :
    Integrable (fun v => f v * φ v) := by
  obtain ⟨_,_,h⟩ := a.bounded
  exact k.mul_bdd a.cont.aestronglyMeasurable (ae_of_all _ h)

theorem Rapid.left_int (a : Rapid φ) (k : Integrable f) :
    Integrable (fun v => φ v * f v) := by
  obtain ⟨_,_,h⟩ := a.bounded
  exact k.bdd_mul a.cont.aestronglyMeasurable (ae_of_all _ h)

theorem clip_int (a : Integrable f) (n) :
    Integrable (fun v => f v * clip n v) :=
  a.mul_bdd (clip_smooth n).continuous.aestronglyMeasurable (ae_of_all _ (clip_le n))

theorem clip_integral (a : Integrable f) :
    Tendsto (fun n => ∫ v, f v * clip n v) atTop (𝓝 (∫ v, f v)) := by
  refine tendsto_integral_of_dominated_convergence (fun v => ‖f v‖)
    (fun n => (clip_int a n).1) a.norm (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => by simpa using (clip_lim v).const_mul (f v))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (clip_le n v)

theorem dx_clip_int (a : Integrable f) (i n) :
    Integrable (fun v => f v * dx i (clip n) v) := by
  obtain ⟨C,_,h⟩ := dx_clip_bound
  have k : Continuous (dx i (clip n)) :=
    ((clip_smooth n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact a.mul_bdd k.aestronglyMeasurable (ae_of_all _ (h i n))

theorem dx_clip_integral (a : Integrable f) (i) :
    Tendsto (fun n => ∫ v, f v * dx i (clip n) v) atTop (𝓝 0) := by
  obtain ⟨C,c,h⟩ := dx_clip_bound
  rw [show (0:ℝ) = ∫ _ : Velocity, (0:ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun v => ‖f v‖ * C)
    (fun n => (dx_clip_int a i n).1) (a.norm.mul_const C)
    (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => by simpa using (dx_clip_lim i v).const_mul (f v))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((h i n v).trans
    (mul_le_of_le_one_left c (shrink_le _))) (norm_nonneg _)

theorem WeakPartial.short (h : WeakPartial i f g) (a : Integrable f) (b : Integrable g)
    (t : ShortTest φ) :
    (∫ v, f v * dx i φ v) = -∫ v, g v * φ v := by
  have p := (clip_integral ((t.r₁ i).right_int a)).add (dx_clip_integral (t.r.right_int a) i)
  rw [add_zero] at p
  refine tendsto_nhds_unique (p.congr (fun n => ?_))
    (clip_integral (t.r.right_int b)).neg
  have k := h (fun v => φ v * clip n v) (t.contDiff.mul (clip_smooth n)) (clip_support n).mul_left
  rw [← integral_add (clip_int ((t.r₁ i).right_int a) n) (dx_clip_int (t.r.right_int a) i n)]
  convert k using 2
  · funext v
    rw [dx_mul _ _ t.d ((clip_smooth n).differentiable one_ne_zero)]
    ring
  · simp only [mul_assoc]

end KacLandau
end

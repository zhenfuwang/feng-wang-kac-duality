import KacLandau.JointFisherTensor

/-! # Smooth compactly supported squares have finite weighted information -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

set_option maxHeartbeats 600000 in
theorem square_cost {P : PDF Velocity} {B : Velocity → ℝ}
    (d : ContDiff ℝ 1 B) (k : HasCompactSupport B)
    (h : P.val = fun v => B v ^ 2) (γ : ℝ) : FiniteFisher γ P := by
  let p (v : Velocity) (i : Axis) := 2 * dx i B v / B v
  have c (i) : Continuous (dx i B) :=
    (d.continuous_fderiv (by decide)).clm_apply continuous_const
  have m (i) : Measurable (fun v => p v i) :=
    (measurable_const.mul (c i).measurable).div d.continuous.measurable
  have D : ContDiff ℝ 1 P.val := h.symm ▸ (d.pow 2)
  refine ⟨p,m,?_,?_⟩
  · intro i φ e l
    have r (v) : P v * p v i = dx i P.val v := by
      rw [h,dx_sq _ _ (d.differentiable (by decide))]
      unfold p
      by_cases hv : B v = 0
      · simp [hv]
      field_simp
    simp_rw [r]
    have f : Continuous (dx i P.val) :=
      (D.continuous_fderiv (by decide)).clm_apply continuous_const
    have g : Continuous (dx i φ) :=
      (e.continuous_fderiv (by decide)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((f.mul e.continuous).integrable_of_hasCompactSupport l.mul_left)
      ((D.continuous.mul g).integrable_of_hasCompactSupport (l.fderiv_apply ℝ (basis i)).mul_left)
      ((D.continuous.mul e.continuous).integrable_of_hasCompactSupport l.mul_left)
      (fun x _ => D.differentiable (by decide) x) (fun x _ => e.differentiable (by decide) x)
  rw [PDF.expect_int]
  let F (i : Axis) (v : Velocity) := br (fisherOrder γ) v * (2 * dx i B v) ^ 2
  have j (i) : Integrable (F i) := by
    have q : HasCompactSupport (dx i B) := k.fderiv_apply ℝ (basis i)
    have r : HasCompactSupport (fun v => (2 * dx i B v)^2) :=
      q.comp_left (g := fun a : ℝ => (2*a)^2) (by simp)
    have a : Continuous (F i) := (br_cont _).mul ((continuous_const.mul (c i)).pow 2)
    exact a.integrable_of_hasCompactSupport r.mul_left
  have u : Measurable (fun v => vecSq (p v)) :=
    Finset.measurable_fun_sum _ fun i _ => (m i).pow_const _
  refine (integrable_finsetSum Finset.univ (fun i _ => j i)).mono'
    (P.meas.mul ((br_cont _).measurable.mul u)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.nonneg v) (mul_nonneg (br_pos _ _).le (vecSq_nn _))),h]
  simp only [vecSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold p F
  by_cases hv : B v = 0
  · rw [hv,show (0:ℝ)^2 = 0 by norm_num,zero_mul]
    exact mul_nonneg (br_pos _ _).le (sq_nonneg _)
  exact le_of_eq (by field_simp)

end KacLandau.Hard
end

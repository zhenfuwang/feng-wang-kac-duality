import KacLandau.Article

/-! # The literal logarithmic-gradient integral for C¹ initial data -/

noncomputable section
open MeasureTheory Filter
namespace KacLandau

/-- A bridge from the classical integral in §1.3. The value assigned to
the logarithmic derivative at a zero of the density does not matter. -/
theorem FiniteFisher.of_log {P : PDF Velocity} {γ : ℝ} (c : ContDiff ℝ 1 P.val)
    (i : Integrable (fun v => br (fisherOrder γ) v *
      vecSq (grad (fun x => Real.log (P x)) v)) P.prob) : FiniteFisher γ P := by
  let p (v : Velocity) (j : Axis) := dx j P.val v / P v
  have d := c.differentiable one_ne_zero
  have m (j) : Continuous (dx j P.val) := (c.continuous_fderiv (by decide)).clm_apply continuous_const
  refine ⟨p,fun j => (m j).measurable.div P.meas,fun j => ?_,?_⟩
  · have y (v) : P v * p v j = dx j P.val v := by
      by_cases z : P v = 0
      · have l : IsLocalMin P.val v := Eventually.of_forall fun x => z.le.trans (P.nonneg x)
        rw [z,zero_mul,dx,dir,l.fderiv_eq_zero]
        rfl
      exact mul_div_cancel₀ _ z
    intro φ h k
    simp only [y]
    have b : Continuous (dx j φ) := (h.continuous_fderiv (by decide)).clm_apply continuous_const
    exact dx_ibp j d (h.differentiable one_ne_zero)
      (((m j).mul h.continuous).integrable_of_hasCompactSupport k.mul_left)
      ((c.continuous.mul b).integrable_of_hasCompactSupport (k.fderiv_apply ℝ _).mul_left)
      ((c.continuous.mul h.continuous).integrable_of_hasCompactSupport k.mul_left)
  · refine i.congr ?_
    filter_upwards [P.prob_pos] with x hx
    have y : grad (fun v => Real.log (P v)) x = p x := by
      funext j
      rw [grad,dir,((d x).hasFDerivAt.log hx.ne').fderiv,smul_apply,smul_eq_mul]
      exact (div_eq_inv_mul _ _).symm
    rw [y]

namespace Article

/-- Optional C¹ datum specialization with exactly the integral of |∇ log f₀|². -/
theorem classical_fisher {f : Curve} {a : ScalarField} {F : Ensemble} {γ T M m : ℝ}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (c : ContDiff ℝ 1 (f 0).val)
    (info : Integrable (fun v => br (max (-γ) (2*γ+6)) v *
      vecSq (grad (fun x => Real.log (f 0 x)) v)) (f 0).prob)
    (hm : max 6 (2*γ+8) < m) (moment : Integrable (br m) (f 0).prob) (p : 0 < T) :
    UniformChaos T F f :=
  bounded_tests h (FiniteFisher.of_log c info) ⟨m,hm,moment⟩ p sys

end Article
end KacLandau
end

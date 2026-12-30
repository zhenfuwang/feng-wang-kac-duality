import KacLandau.PrintedLowerField

/-! # Unnormalized variational lower bounds for the classical joint integral -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open JointFisher MaxwellMolecules

variable {F : Config 2 → ℝ} {c : ℝ}

theorem rawFisher_mul (p : 0 < c) (d : ContDiff ℝ 1 F) :
    rawFisher (fun x => c * F x) = ENNReal.ofReal c * rawFisher F := by
  unfold rawFisher
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul p.le,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul (d.differentiable (by decide) x),_root_.smul_apply,smul_eq_mul,
    mul_pow,mul_div_mul_comm,show c^2/c = c by field_simp]

theorem rawFisher_pdf {P : PDF (Config 2)} (d : ContDiff ℝ 2 P.val) :
    rawFisher P.val = P.jointFisher :=
  (PDF.jointFisher_eq_lintegral d).symm

theorem test_le_rawFisher (d : ContDiff ℝ 1 F) (i : Integrable F)
    (n : ∀ x, 0 ≤ F x) (m : 0 < ∫ x, F x) (v : Field 2) :
    ENNReal.ofReal (∫ x, F x * integrand v x) ≤ rawFisher F := by
  let c := ∫ x, F x
  let P : PDF (Config 2) :=
    ⟨fun x => c⁻¹ * F x,measurable_const.mul d.continuous.measurable,
      fun x => mul_nonneg (inv_nonneg.mpr m.le) (n x),i.const_mul _,
      by rw [integral_const_mul]; exact inv_mul_cancel₀ m.ne'⟩
  have a : ContDiff ℝ 1 P.val := contDiff_const.mul d
  have j : ENNReal.ofReal (∫ x, integrand v x ∂P.prob) ≤ rawFisher P.val :=
    (le_iSup (fun w : Field 2 => ENNReal.ofReal (∫ x, integrand w x ∂P.prob)) v).trans
      (JointFisher.upper a)
  have e : F = fun x => c * P x := by
    funext x
    change F x = c * (c⁻¹ * F x)
    rw [← mul_assoc,mul_inv_cancel₀ m.ne',one_mul]
  rw [e,rawFisher_mul m a]
  simp_rw [mul_assoc c]
  rw [integral_const_mul,ENNReal.ofReal_mul m.le,← PDF.expect]
  exact mul_le_mul' le_rfl j

end KacLandau.Appendix.Printed
end

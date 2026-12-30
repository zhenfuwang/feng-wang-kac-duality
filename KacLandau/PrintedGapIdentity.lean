import KacLandau.PrintedBase
import KacLandau.PrintedTailBasic

/-! # A variational upper bound with the exact squared error in the score -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed.Gap

open MaxwellMolecules JointFisher

private theorem complete {a u : ℝ} (b : ℝ) (p : 0 < a) :
    b^2/a = (-2 * (b*u) - a*u^2) + a * (b/a + u)^2 := by
  field_simp
  ring

/-- A test of the unnormalized joint density has a computable gap to its
classical information. A summable majorant suffices for this direction. -/
theorem upper {F : Plane → ℝ} (d : ContDiff ℝ 1 F) (i : Integrable F)
    (n : ∀ x, 0 < F x) (w : Field 2) (G : Index 2 → Plane → ℝ)
    (j : ∀ r, Integrable (G r))
    (b : ∀ r x, F x * (fderiv ℝ F x (unit r) / F x + coord r (w.val x))^2 ≤ G r x) :
    rawFisher F ≤ ENNReal.ofReal ((∫ x, F x * integrand w x) + ∑ r, ∫ x, G r x) := by
  let Z := ∫ x, F x
  have z : 0 < Z := integral_pos_of_integrable_nonneg_nonzero d.continuous i (fun x => (n x).le)
    (n 0).ne'
  let P : PDF Plane :=
    ⟨fun x => Z⁻¹ * F x,measurable_const.mul d.continuous.measurable,
      fun x => mul_nonneg (inv_nonneg.mpr z.le) (n x).le,i.const_mul _,
      by rw [integral_const_mul]; exact inv_mul_cancel₀ z.ne'⟩
  have a : ContDiff ℝ 1 P.val := contDiff_const.mul d
  obtain ⟨u,y⟩ := payoff_int a w
  have o : (∫ x, F x * integrand w x) = ∫ x, Z * payoff P w x := by
    rw [integral_const_mul,← y,PDF.expect,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change F x * integrand w x = Z * (Z⁻¹ * F x * integrand w x)
      rw [← mul_assoc,mul_inv_cancel_left₀ z.ne'])
  let H (x) := Z * payoff P w x + ∑ r, G r x
  have v (x) : (∑ r, (fderiv ℝ F x (unit r))^2 / F x) ≤ H x := by
    unfold H
    rw [payoff_expand,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [complete (u := coord r (w.val x)) _ (n x)]
    refine add_le_add (le_of_eq ?_) (b r x)
    have e : P.val = fun x => Z⁻¹ * F x := rfl
    rw [derivative,e,fderiv_const_mul (d.differentiable (by decide) x),_root_.smul_apply,
      smul_eq_mul]
    field_simp
  have j' := integrable_finsetSum Finset.univ (fun r _ => j r)
  have m : Integrable H := (u.const_mul Z).fun_add j'
  have l : ∀ x, 0 ≤ H x := fun x =>
    (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (n x).le).trans (v x)
  rw [o,← integral_finsetSum _ (fun r _ => j r),← integral_add (u.const_mul Z) j']
  change _ ≤ ENNReal.ofReal (∫ x, H x)
  rw [ofReal_integral_eq_lintegral_ofReal m (ae_of_all _ l)]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (v x)

end KacLandau.Appendix.Printed.Gap
end

import KacLandau.BarrierEntropyEnergy

/-! # Normalization of the square-root formula in Appendix A

In the ordered-pair sum, the coefficient of the quadratic expression
in the square root is four times the coefficient of the weighted
logarithmic expression. -/

noncomputable section
open Finset MeasureTheory
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε : ℝ} {χ : ℝ → ℝ} {g : PDF (Config n)}

theorem root_form (h : Regular γ ε χ g) (x : Config n) (i j : Fin n) (A : Mat) :
    g x * form A (relGrad i j (fun y => Real.log (g y)) x)
      (relGrad i j (fun y => Real.log (g y)) x) =
    4 * form A (relGrad i j (fun y => √(g y)) x) (relGrad i j (fun y => √(g y)) x) := by
  have d := (h.smooth.differentiable one_ne_zero x).hasFDerivAt
  have p : 0 < g x := h.pos x
  have q := Real.sqrt_pos.mpr p
  simp only [form,contract,outer,relGrad,(d.log p.ne').fderiv,(d.sqrt p.ne').fderiv,
    _root_.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

def rootDensity (γ ε : ℝ) (χ : ℝ → ℝ) (g : PDF (Config n)) (x : Config n) :=
  (∑ i, ∑ j, χ (‖x i - x j‖ / ε) * form (diffusion γ (x i - x j))
    (relGrad i j (fun y => √(g y)) x) (relGrad i j (fun y => √(g y)) x)) / (2 * n)

theorem production_eq_root (h : Regular γ ε χ g) :
    production γ ε χ g = 4 * ∫ x, rootDensity γ ε χ g x := by
  rw [production_eq_cartesian h,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [cartesian,rootDensity,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc,root_form h,mul_left_comm]

end KacLandau.Barrier.Entropy
end

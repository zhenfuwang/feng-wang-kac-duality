import KacLandau.BarrierEntropy

/-! # Normalization of the entropy production in Cartesian coordinates

The angular formula uses ordered pairs of axes and particles. Contracting
the two angular velocities gives precisely the factor 1/(2n) in the
Cartesian squared logarithmic gradient of Section 5.
-/

noncomputable section
open Finset MeasureTheory
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε : ℝ} {χ : ℝ → ℝ} {g : PDF (Config n)}

private theorem spin_square (z : Velocity) (p : Vec) :
    ∑ a, ∑ b, (dot (spin a b z).ofLp p)^2 = 2 * form (transverse z) p p := by
  rw [form,← sum_spin_form z (outer p p)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [dot,sq,form,contract,outer,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem tangent_log (h : Regular γ ε χ g) (x : Config n) (i j : Fin n) (a b : Axis) :
    tangent (i,j,a,b) g.val x =
      g x / 2 * dot (spin a b (x i - x j)).ofLp
        (relGrad i j (fun y => Real.log (g y)) x) := by
  have d := ((h.smooth.differentiable one_ne_zero x).hasFDerivAt.log (h.pos x).ne').fderiv
  have e : dot (spin a b (x i - x j)).ofLp
      (relGrad i j (fun y => Real.log (g y)) x) =
      fderiv ℝ (fun y => Real.log (g y)) x (kick i j (spin a b (x i - x j))) :=
    (expand_linear (kick i j) (fderiv ℝ (fun y => Real.log (g y)) x) _).symm
  rw [e,d]
  simp only [tangent,firstV,rel,map_smul,_root_.smul_apply,smul_eq_mul]
  have z := h.pos x
  field_simp

def cartesian (γ ε : ℝ) (χ : ℝ → ℝ) (g : PDF (Config n)) (x : Config n) :=
  (∑ i, ∑ j, χ (‖x i - x j‖ / ε) * g x *
    form (diffusion γ (x i - x j)) (relGrad i j (fun y => Real.log (g y)) x)
      (relGrad i j (fun y => Real.log (g y)) x)) / (2 * n)

theorem square_eq_cartesian (h : Regular γ ε χ g) (x : Config n) :
    (∑ l : Label n, square l (rate γ ε χ l) g.val x) = cartesian γ ε χ g x := by
  have d (z : Velocity) (p : Vec) : form (diffusion γ z) p p =
      ‖z‖ ^ γ * form (transverse z) p p := by
    simp only [form,contract,diffusion,mul_sum,mul_assoc]
  simp only [cartesian,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [square,rate,rel,tangent_log h,mul_pow,← sum_div,← mul_sum,spin_square,d]
  have z := h.pos x
  field_simp

theorem production_eq_cartesian (h : Regular γ ε χ g) :
    production γ ε χ g = ∫ x, cartesian γ ε χ g x := by
  simp_rw [← square_eq_cartesian h]
  exact (integral_finsetSum _ (fun l _ => h.finite l)).symm

end KacLandau.Barrier.Entropy
end

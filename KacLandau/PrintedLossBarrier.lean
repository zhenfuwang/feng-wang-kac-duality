import KacLandau.PrintedLossExistence
import KacLandau.JointFullEnhanced

/-! # Comparison with a spreading Gaussian and a constant

The product of the two core densities is covered by a fixed Gaussian.
Whenever one particle is outside the core, the product is already below
a constant of the order of the flat background density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Parabolic
open Real

variable {A D b T : ℝ} {R : Velocity → ℝ} {G : Path}

private def height (A D : ℝ) := (A+D)^2 * exp (A^2)

def envelope (A D : ℝ) (x : Plane) :=
  height A D * exp (-(1/4 * energy x))

theorem envelope_nn (A D : ℝ) (x : Plane) : 0 ≤ envelope A D x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (exp_pos _).le

theorem envelope_int (A D : ℝ) : Integrable (envelope A D) :=
  (PDF.tensor_exp (gaussian_int (1/4) (by norm_num)) le_rfl 2).1.const_mul _

private theorem initial_barrier (a : 1 ≤ A) (d : 0 < D)
    (h : b ∈ Ioc (0:ℝ) 1) (u : ∀ x, 0 < R x)
    (v : ∀ x, R x ≤ A+D*(b^6)^4) (z : ∀ x, A < ‖x‖ → R x ≤ D*(b^6)^4)
    (x : Plane) :
    prod R x ≤ Entropy.gaussian (height A D) 1 x + (A+D)*D*(b^6)^4 := by
  have m := zero_lt_one.trans_le a
  have k (y) : R y ≤ A+D := (v y).trans (add_le_add le_rfl
    (mul_le_of_le_one_right d.le (pow_le_one₀ (pow_nonneg h.1.le _) (pow_le_one₀ h.1.le h.2))))
  have g : 0 ≤ Entropy.gaussian (height A D) 1 x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (exp_pos _).le
  by_cases e : ‖x 0‖ ≤ A ∧ ‖x 1‖ ≤ A
  · have l : energy x ≤ 2 * A^2 := by
      rw [energy,total,Fin.sum_univ_two,kinetic,kinetic,two_mul]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) e.1 2)
        (pow_le_pow_left₀ (norm_nonneg _) e.2 2)
    refine le_add_of_le_of_nonneg
      ((mul_le_mul (k _) (k _) (u _).le (add_pos m d).le).trans ?_) (by positivity)
    rw [Entropy.gaussian,height,Real.log_one,mul_zero,mul_one,mul_assoc,← exp_add,← sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))
  refine le_add_of_nonneg_of_le g ?_
  rw [prod,mul_assoc]
  rcases not_and_or.mp e with j|j
  · rw [mul_comm (R _)]
    exact mul_le_mul (k _) (z _ (not_le.mp j)) (u _).le (add_pos m d).le
  exact mul_le_mul (k _) (z _ (not_le.mp j)) (u _).le (add_pos m d).le

theorem scaled_barrier (a : 1 ≤ A) (d : 0 < D)
    (h : b ∈ Ioc (0:ℝ) 1) (w : 2*(b^6)^2*T ≤ 1)
    (e : Scaled b G) (i : G 0 = prod R) (u : ∀ x, 0 < R x)
    (v : ∀ x, R x ≤ A+D*(b^6)^4) (z : ∀ x, A < ‖x‖ → R x ≤ D*(b^6)^4)
    {s : ℝ} (t : s ∈ Icc 0 T) (x : Plane) :
    G s x ≤ envelope A D x + (A+D)*D*(b^6)^4 := by
  let r := 1 + 2*(b^6)^2*s
  have p : 1 ≤ r := le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) t.1)
  have l : r ≤ 2 := by
    unfold r
    linarith [mul_le_mul_of_nonneg_left t.2 (by positivity : 0 ≤ 2*(b^6)^2)]
  have m : Entropy.gaussian (height A D) r x ≤ envelope A D x := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    have g : (1/4)*energy x ≤ energy x / (2*r) := by
      rw [le_div_iff₀ (by linarith : 0 < 2*r)]
      linarith only [mul_le_mul_of_nonneg_left l (energy_nn x)]
    linarith [mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(3 * ((2:ℕ):ℝ)/2) ≤ 0)
      (Real.log_nonneg p)]
  have B := Entropy.gaussian_solution (n := 2) (-3) (height A D) T (resCut b)
    (sq_nonneg (b^6))
  have C := JointFisher.Angular.Full.constant_solution (n := 2) (-3) ((b^6)^2) (resCut b) T
    ((A+D)*D*(b^6)^4)
  have bd : G s x - Entropy.gaussian (height A D) r x ≤ (A+D)*D*(b^6)^4 := by
    refine ((e.classical T).sub B).comparison C (sq_nonneg _)
      (fun j => (step_unit h _).1) (fun y => ?_) t x
    simp only [Pi.sub_apply,i,mul_zero,add_zero]
    exact sub_le_iff_le_add'.mpr (initial_barrier a d h u v z y)
  linarith only [bd,m]

end KacLandau.Appendix.Printed
end

import KacLandau.ParabolicKernel

/-! # Uniform spatial bounds for two derivatives of the heat kernel -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}

open scoped RealInnerProductSpace

def B (n : ℕ) : Config n →L[ℝ] Config n →L[ℝ] ℝ :=
  ∑ i : Fin n, (innerSL ℝ (E := Velocity)).bilinearComp
    (proj i : Config n →L[ℝ] Velocity) (proj i : Config n →L[ℝ] Velocity)

theorem energy_B (x : Config n) : energy x = B n x x := by
  simp only [energy,KacLandau.total,kinetic,B,_root_.sum_apply,bilinearComp_apply,
    proj_apply]
  exact Finset.sum_congr rfl fun i _ => (real_inner_self_eq_norm_sq (x i)).symm

def slope (n : ℕ) (d : ℝ) : Config n →L[ℝ] Config n →L[ℝ] ℝ :=
  (-((2*d)⁻¹)) • (B n + (B n).flip)

theorem K_first (d : ℝ) (x : Config n) :
    fderiv ℝ (K d) x = K d x • slope n d x := by
  have h : HasFDerivAt energy ((B n + (B n).flip) x) x := by
    rw [show (energy : Config n → ℝ) = fun y => B n y y from funext energy_B]
    simpa using (B n).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have v : HasFDerivAt (fun y => -(3*n/2:ℝ) * log d - energy y / (2*d))
      (slope n d x) x := by
    have e : slope n d x = -((2*d)⁻¹ • (B n + (B n).flip) x) := by
      ext u
      simp only [slope,_root_.smul_apply,_root_.neg_apply,smul_eq_mul,neg_mul]
    rw [e]
    simpa only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul] using
      ((h.const_smul ((2*d)⁻¹)).const_sub (-(3*n/2:ℝ) * log d))
  have y := (v.exp.const_smul (C n)).fderiv
  rw [smul_smul] at y
  exact y

theorem K_second (d : ℝ) (x : Config n) :
    fderiv ℝ (fderiv ℝ (K d)) x = K d x • slope n d +
      (K d x • slope n d x).smulRight (slope n d x) := by
  rw [show fderiv ℝ (K d) = (fun z => K d z • slope n d z) from funext fun y => K_first d y]
  erw [((((K_smooth d).differentiable (by decide) x).hasFDerivAt).smul
    (slope n d).hasFDerivAt).fderiv,K_first]

def peak (n : ℕ) (d : ℝ) := C n * exp (-(3 * n / 2) * log d)

theorem peak_pos (n : ℕ) (d : ℝ) : 0 < peak n d := mul_pos amplitude (exp_pos _)

theorem K_form (d : ℝ) (x : Config n) :
    K d x = peak n d * exp (-(energy x / (2*d))) := by
  unfold K gaussian peak
  rw [sub_eq_add_neg,exp_add,mul_assoc]

theorem K_le (p : 0 < d) (x : Config n) : ‖K d x‖ ≤ peak n d := by
  rw [Real.norm_of_nonneg (K_pos _ _).le,K_form]
  exact mul_le_of_le_one_right (peak_pos _ _).le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (energy_nn _) (by positivity))))

theorem K_quad (p : 0 < d) (x : Config n) :
    ‖K d x‖ * ‖x‖ ^ 2 ≤ peak n d * (2*d) := by
  rw [Real.norm_of_nonneg (K_pos _ _).le]
  refine (mul_le_mul_of_nonneg_left (norm_sq_le_energy _) (K_pos _ _).le).trans ?_
  rw [K_form,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (peak_pos n d).le
  have v := (mul_exp_neg_le_exp_neg_one (energy x / (2*d))).trans
    (exp_le_one_iff.mpr (by norm_num))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm] at v
  exact v

theorem K_deriv_bound (p : 0 < d) (x : Config n) :
    ‖fderiv ℝ (K d) x‖ ≤ (peak n d + peak n d*(2*d)) * ‖slope n d‖ := by
  rw [K_first,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((slope n d).le_opNorm x) (norm_nonneg _)).trans ?_
  rw [mul_comm ‖slope n d‖,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (slope n d))
  have t : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  refine (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans ?_
  rw [mul_add,mul_one]
  exact add_le_add (K_le p x) (K_quad p x)

theorem K_second_bound (p : 0 < d) (x : Config n) :
    ‖fderiv ℝ (fderiv ℝ (K d)) x‖ ≤ peak n d * ‖slope n d‖ +
      peak n d*(2*d) * ‖slope n d‖ ^ 2 := by
  rw [K_second]
  refine (norm_add_le (K d x • slope n d) ((K d x • slope n d x).smulRight (slope n d x))).trans ?_
  refine (add_le_add_left (opNorm_smul_le (K d x) (slope n d)) _).trans ?_
  rw [norm_smulRight_apply,norm_smul,mul_assoc ‖K d x‖ ‖slope n d x‖,← sq]
  refine add_le_add (mul_le_mul_of_nonneg_right (K_le p x) (norm_nonneg (slope n d))) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((slope n d).le_opNorm x) 2) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_comm (‖slope n d‖ ^ 2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (K_quad p x) (sq_nonneg _)

end KacLandau.Barrier.Heat
end

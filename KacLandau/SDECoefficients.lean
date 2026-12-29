import KacLandau.Master
import KacLandau.SmoothKernel
import KacLandau.CollisionMoment

/-!
# Kac's stochastic system, §1.2. Diffusion and antisymmetric edge noise

We take the symmetric square root of the Landau matrix. Its evenness is
essential because reversing an edge must change the sign of the Brownian
increment alone. The formulas include the collision diagonal.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace KacLandau.SDE

def sigma (γ : ℝ) (z : Velocity) : Mat :=
  fun i j => (√(‖z‖ ^ γ) / ‖z‖) * transverse z i j

def column (γ : ℝ) (z : Velocity) (a : Axis) : Velocity :=
  WithLp.toLp 2 (fun i => sigma γ z i a)

def b (γ : ℝ) (z : Velocity) : Velocity := WithLp.toLp 2 (drift γ z)

variable (γ : ℝ) (z : Velocity) (i j : Axis)

@[simp] theorem sigma_zero : sigma γ 0 i j = 0 := by simp [sigma]

@[fun_prop] theorem sigma_meas : Measurable (fun x => sigma γ x i j) := by
  exact ((Measurable.sqrt (by fun_prop)).div (by fun_prop)).mul
    (transverse_diff i j).continuous.measurable

theorem sigma_symm : sigma γ z i j = sigma γ z j i := by
  simp only [sigma,transverse,eq_comm,mul_comm (z i)]

theorem sigma_neg : sigma γ (-z) i j = sigma γ z i j := by
  simp [sigma,transverse,kinetic]

theorem column_neg (a : Axis) : column γ (-z) a = column γ z a :=
  PiLp.ext fun _ => sigma_neg _ _ _ _

theorem b_neg : b γ (-z) = -b γ z := PiLp.ext fun _ => drift_neg _ _ _

@[simp] theorem b_zero : b γ 0 = 0 := PiLp.ext fun _ => drift_zero _ _

theorem column_tangent (a : Axis) : ⟪z,column γ z a⟫ = 0 := by
  rw [← dot_vel]
  change ∑ k, z k * sigma γ z k a = 0
  simp_rw [sigma_symm γ z _ a,sigma,mul_left_comm (z _),← mul_sum,transverse_null,mul_zero]

private theorem transverse_mul :
    ∑ a, transverse z i a * transverse z j a = kinetic z * transverse z i j := by
  calc
    _ = (∑ a, (if j = a then kinetic z else 0) * transverse z i a) -
        z j * ∑ a, z a * transverse z i a := by
          rw [mul_sum,← sum_sub_distrib]
          refine sum_congr rfl fun a _ => ?_
          unfold transverse
          ring
    _ = _ := by simp [ite_mul,transverse_null]

theorem sigma_covariance :
    ∑ a, sigma γ z i a * sigma γ z j a = diffusion γ z i j := by
  by_cases hz : z = 0
  · simp [hz]
  calc
    _ = (√(‖z‖ ^ γ) / ‖z‖)^2 * ∑ a, transverse z i a * transverse z j a := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by unfold sigma; ring
    _ = _ := by
          rw [div_pow,Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _),
            transverse_mul,kinetic,diffusion,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem sigma_psd (u : Velocity) : 0 ≤ form (sigma γ z) u.ofLp u.ofLp := by
  have he : form (sigma γ z) u.ofLp u.ofLp =
      √(‖z‖ ^ γ) / ‖z‖ * form (transverse z) u.ofLp u.ofLp := by
    simp only [form,contract,sigma,mul_sum,mul_assoc]
  rw [he,transverse_form]
  exact mul_nonneg (by positivity) (gram_nn _ _)

theorem sigma_contraction (H : Mat) :
    ∑ a, form H (column γ z a).ofLp (column γ z a).ofLp = contract (diffusion γ z) H := by
  change (∑ a, ∑ r, ∑ s, H r s * (sigma γ z r a * sigma γ z s a)) = _
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [← mul_sum,sigma_covariance,mul_comm]

end KacLandau.SDE
end

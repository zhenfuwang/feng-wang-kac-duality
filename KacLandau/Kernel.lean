import KacLandau.Rotation

/-! # The Landau diffusion matrix and drift vector -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace KacLandau

abbrev Vec := Axis → ℝ
abbrev Mat := Axis → Axis → ℝ

/-- The unweighted transverse matrix, before multiplication by the power law. -/
def transverse (z : Velocity) : Mat := fun i j =>
  (if i = j then kinetic z else 0) - z i * z j

def diffusion (γ : ℝ) (z : Velocity) : Mat := fun i j => ‖z‖ ^ γ * transverse z i j

def drift (γ : ℝ) (z : Velocity) : Vec := fun i => -2 * ‖z‖ ^ γ * z i

def dot (u v : Vec) := ∑ i, u i * v i
def contract (A H : Mat) := ∑ i, ∑ j, A i j * H i j
def outer (u v : Vec) : Mat := fun i j => u i * v j
def form (A : Mat) (u v : Vec) := contract A (outer u v)

variable (γ : ℝ) (z : Velocity) (i j : Axis)

theorem diffusion_symm : diffusion γ z i j = diffusion γ z j i := by
  simp only [diffusion,transverse,mul_comm (z i),eq_comm]

theorem diffusion_neg : diffusion γ (-z) i j = diffusion γ z i j := by
  simp [diffusion,transverse,kinetic]

theorem drift_neg : drift γ (-z) i = -drift γ z i := by simp [drift]

@[simp] theorem diffusion_zero : diffusion γ 0 i j = 0 := by
  simp [diffusion,transverse,kinetic]

@[simp] theorem drift_zero : drift γ 0 i = 0 := by simp [drift]

@[fun_prop] theorem diffusion_meas : Measurable (fun x => diffusion γ x i j) := by
  unfold diffusion transverse kinetic
  split_ifs <;> fun_prop

@[fun_prop] theorem drift_meas : Measurable (fun x => drift γ x i) := by
  unfold drift
  fun_prop

theorem transverse_le : |transverse z i j| ≤ 2 * ‖z‖^2 := by
  unfold transverse kinetic
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,two_mul]
  refine add_le_add ?_ ((mul_le_mul (axis_bound z i) (axis_bound z j)
    (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
  split <;> simp [abs_of_nonneg]

theorem diffusion_le : |diffusion γ z i j| ≤ 2 * (‖z‖^γ * ‖z‖^2) := by
  rw [diffusion,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (transverse_le _ _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem drift_le : |drift γ z i| ≤ 2 * (‖z‖^γ * ‖z‖) := by
  rw [drift,mul_assoc,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  gcongr
  exact axis_bound _ _

set_option maxHeartbeats 800000 in
theorem spin_covariance :
    ∑ a, ∑ b, spin a b z i * spin a b z j = 2 * transverse z i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Axis,Fin.sum_univ_succ,spin_apply,transverse,kinetic,EuclideanSpace.real_norm_sq_eq] <;> ring

theorem spin_trace :
    ∑ a, ∑ b, spin a b (spin a b z) i = -4 * z i := by
  fin_cases i <;> simp [Axis,spin_apply] <;> ring

end KacLandau
end

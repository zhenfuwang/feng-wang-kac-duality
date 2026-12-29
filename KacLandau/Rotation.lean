import KacLandau.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Coordinate-plane rotations

We sum over ordered pairs of axes. Reversing the order reverses the angular
velocity. The diagonal entries give the identity transformation.
-/

noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace KacLandau

def basis (i : Axis) : Velocity := EuclideanSpace.single i (1:ℝ)

@[simp] theorem basis_apply (i j : Axis) : basis i j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ _ _ _

@[simp] theorem inner_basis (x : Velocity) (i : Axis) : ⟪x,basis i⟫ = x i := by
  simp [basis,EuclideanSpace.inner_single_right]

@[simp] theorem basis_inner (i : Axis) (x : Velocity) : ⟪basis i,x⟫ = x i := by
  rw [real_inner_comm,inner_basis]

@[simp] theorem norm_basis (i : Axis) : ‖basis i‖ = 1 := by simp [basis]

theorem axis_bound (x : Velocity) (i : Axis) : |x i| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x i)

theorem basis_sum (x : Velocity) : ∑ i, x i • basis i = x := by
  apply PiLp.ext
  intro j
  simp

def spin (a b : Axis) (z : Velocity) : Velocity := z a • basis b - z b • basis a

variable (a b : Axis) (x y z : Velocity)

theorem spin_apply (i : Axis) :
    spin a b z i = z a * (if i = b then 1 else 0) - z b * (if i = a then 1 else 0) := by
  simp [spin,PiLp.smul_apply]

@[simp] theorem spin_diag : spin a a z = 0 := by simp [spin]

@[simp] theorem spin_zero : spin a b 0 = 0 := by simp [spin]

theorem spin_add : spin a b (x+y) = spin a b x + spin a b y := by
  simp only [spin,PiLp.add_apply,add_smul]; abel

theorem spin_smul (t : ℝ) : spin a b (t • z) = t • spin a b z := by
  simp only [spin,PiLp.smul_apply,smul_eq_mul,smul_sub,mul_smul]

theorem spin_skew : ⟪spin a b x,y⟫ = -⟪x,spin a b y⟫ := by
  simp only [spin,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_basis,basis_inner]
  ring

theorem spin_three : spin a b (spin a b (spin a b z)) = - spin a b z := by
  by_cases h : a = b
  · simp [h]
  simp only [spin,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,basis_apply]
  simp [h,Ne.symm h]
  abel

theorem spin_norm : ‖spin a b z‖ ≤ ‖z‖ := by
  have e : ‖spin a b (spin a b z)‖ = ‖spin a b z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,spin_skew,spin_three,inner_neg_right,neg_neg,
      real_inner_self_eq_norm_sq]
  have h := real_inner_le_norm z (-spin a b (spin a b z))
  rw [norm_neg,e,inner_neg_right,← spin_skew,real_inner_self_eq_norm_sq,sq] at h
  rcases (norm_nonneg (spin a b z)).eq_or_lt with eq|lt
  · rw [← eq]; exact norm_nonneg _
  exact le_of_mul_le_mul_right h lt

def turn (a b : Axis) (t : ℝ) (z : Velocity) :=
  z + sin t • spin a b z + (1 - cos t) • spin a b (spin a b z)

@[simp] theorem turn_zero : turn a b 0 z = z := by simp [turn]

@[simp] theorem turn_origin (t : ℝ) : turn a b t 0 = 0 := by simp [turn]

theorem turn_add (t : ℝ) : turn a b t (x+y) = turn a b t x + turn a b t y := by
  simp only [turn,spin_add,smul_add]; abel

theorem turn_smul (t r : ℝ) : turn a b t (r • z) = r • turn a b t z := by
  simp only [turn,spin_smul,smul_add]; module

theorem turn_comp (t s : ℝ) : turn a b t (turn a b s z) = turn a b (t+s) z := by
  simp only [turn,spin_add,spin_smul,spin_three,show ∀ v, spin a b (-v) = -spin a b v from
    fun v => by rw [← neg_one_smul ℝ v,spin_smul,neg_one_smul],
    Real.sin_add,Real.cos_add]
  module

theorem turn_inv (t : ℝ) : turn a b (-t) (turn a b t z) = z := by
  rw [turn_comp,neg_add_cancel,turn_zero]

theorem turn_adjoint (t : ℝ) : ⟪turn a b t x,y⟫ = ⟪x,turn a b (-t) y⟫ := by
  simp only [turn,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    Real.sin_neg,Real.cos_neg,spin_skew]
  ring

@[simp] theorem norm_turn (t : ℝ) : ‖turn a b t z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,turn_adjoint,turn_inv,real_inner_self_eq_norm_sq]

end KacLandau
end

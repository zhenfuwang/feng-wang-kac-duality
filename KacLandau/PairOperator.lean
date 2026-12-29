import KacLandau.Differentials
import KacLandau.Coordinates

/-! # The unnormalized two-particle Landau operator -/

noncomputable section
open Finset
namespace KacLandau

def pairGrad (f : Velocity → ℝ) (v w : Velocity) : Vec :=
  fun i => f w * grad f v i - f v * grad f w i

def pairHess (f : Velocity → ℝ) (v w : Velocity) : Mat :=
  fun i j => f w * hess f v i j + f v * hess f w i j -
    grad f v i * grad f w j - grad f w i * grad f v j

def raw (γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) :=
  pairOp γ (v-w) (pairGrad f v w) (pairHess f v w)

theorem raw_symm (γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) : raw γ f v w = raw γ f w v := by
  unfold raw pairOp contract dot
  rw [← neg_sub v w]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [diffusion_neg]; unfold pairHess; ring
  · exact congrArg (2 * ·) (sum_congr rfl fun i _ => by rw [drift_neg]; unfold pairGrad; ring)

theorem scale_pairOp (γ : ℝ) (z : Velocity) (p : Vec) (A : Mat) (c : ℝ) :
    pairOp γ z (fun i => c * p i) (fun i j => c * A i j) = c * pairOp γ z p A := by
  unfold pairOp contract dot
  rw [mul_add,mul_left_comm c 2]
  simp only [mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

def dualShift (f : Velocity → ℝ) (v w z : Velocity) := f (v+z) * f (w-z)

variable {f : Velocity → ℝ} (v w : Velocity)

theorem dualShift_smooth (d : ContDiff ℝ 2 f) : ContDiff ℝ 2 (dualShift f v w) := by
  unfold dualShift
  fun_prop

theorem dir_plus (d : ContDiff ℝ 2 f) (u : Velocity) :
    dir u (fun z => f (v+z)) 0 = dir u f v := by
  erw [dir_comp _ _ (ContinuousLinearMap.id ℝ _) (fun z => (hasFDerivAt_id z).const_add v)
    (d.differentiable (by decide))]
  simp

theorem dir_minus (d : ContDiff ℝ 2 f) (u : Velocity) :
    dir u (fun z => f (v-z)) 0 = -dir u f v := by
  erw [dir_comp _ _ (-(ContinuousLinearMap.id ℝ _)) (fun z => (hasFDerivAt_id z).const_sub v)
    (d.differentiable (by decide))]
  simp [dir]

theorem dd_plus (d : ContDiff ℝ 2 f) (u y : Velocity) :
    dd u y (fun z => f (v+z)) 0 = dd u y f v := by
  erw [dd_comp _ _ _ (ContinuousLinearMap.id ℝ _) (fun z => (hasFDerivAt_id z).const_add v)
    (by fun_prop) d]
  simp

theorem dd_minus (d : ContDiff ℝ 2 f) (u y : Velocity) :
    dd u y (fun z => f (v-z)) 0 = dd u y f v := by
  erw [dd_comp _ _ _ (-(ContinuousLinearMap.id ℝ _)) (fun z => (hasFDerivAt_id z).const_sub v)
    (by fun_prop) d]
  simp [dd]

theorem dualShift_first (d : ContDiff ℝ 2 f) (i : Axis) :
    dir (basis i) (dualShift f v w) 0 = pairGrad f v w i := by
  have h : ContDiff ℝ 2 (fun z => f (v+z)) := by fun_prop
  have k : ContDiff ℝ 2 (fun z => f (w-z)) := by fun_prop
  unfold dualShift
  rw [dir_mul _ _ (h.differentiable (by decide)) (k.differentiable (by decide)),
    dir_plus _ d,dir_minus _ d,add_zero,sub_zero]
  unfold pairGrad grad
  ring

theorem dualShift_second (d : ContDiff ℝ 2 f) (i j : Axis) :
    dd (basis i) (basis j) (dualShift f v w) 0 = pairHess f v w i j := by
  have h : ContDiff ℝ 2 (fun z => f (v+z)) := by fun_prop
  have k : ContDiff ℝ 2 (fun z => f (w-z)) := by fun_prop
  unfold dualShift
  rw [dd_mul _ _ _ h k,dd_plus _ d,dd_minus _ d,
    dir_plus _ d,dir_minus _ d,dir_plus _ d,dir_minus _ d,add_zero,sub_zero]
  unfold pairHess grad hess
  ring

end KacLandau
end

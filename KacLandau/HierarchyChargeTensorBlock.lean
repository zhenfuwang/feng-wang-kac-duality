import KacLandau.HierarchyChargeTensorSlot

/-! # Block Hessian of the localized tensor weight -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

namespace Transport

def error (γ : ℝ) (k : ℕ) (P : PDF Velocity) (i : Fin n) (j l : Axis) (x : Config n) :=
  aBar γ P.val (x i) j l * (dd (axis i j) (axis i l) (cutoff k) x +
    2 * dir (axis i j) (cutoff k) x * (dx l P.val (x i) / P (x i)))

def Wt (α : ℝ) (k : ℕ) (P : PDF Velocity) (x : Config n) :=
  α * cutoff k x * P.tensor n x

theorem weighted (d : Profile P.val) (p : ∀ y, 0 < P y) (α : ℝ) (k : ℕ)
    (i : Fin n) (j l : Axis) (x : Config n) :
    dd (axis i j) (axis i l) (Wt α k P) x =
      α * cutoff k x * rest P i x * hess P.val (x i) j l +
      P.tensor n x * α * (dd (axis i j) (axis i l) (cutoff k) x +
        dir (axis i j) (cutoff k) x * (dx l P.val (x i) / P (x i)) +
        dir (axis i l) (cutoff k) x * (dx j P.val (x i) / P (x i))) := by
  let G : Config n → ℝ := fun y => α * cutoff k y
  have c : ContDiff ℝ 2 G := contDiff_const.mul (cutoff_smooth k)
  have e (u) : dir u G = fun y => α * dir u (cutoff k) y := by
    funext y
    unfold G
    rw [dir_mul _ _ (differentiable_const _) ((cutoff_smooth k).differentiable
      (by decide))]
    simp [dir]
  have b (u v) : dd u v G x = α * dd u v (cutoff k) x := by
    rw [← dir_dir _ _ _ c,e,dir_mul _ _ (differentiable_const _)
      ((dir_d _ (cutoff_smooth k)).differentiable (by decide)),dir_dir _ _ _ (cutoff_smooth k)]
    simp [dir]
  change dd (axis i j) (axis i l) (fun y => G y * P.tensor n y) x = _
  rw [dd_mul _ _ _ c (d.tensor_smooth n),first d,first d,second d,e,e,b,← factor P i]
  have y := p (x i)
  unfold G
  field_simp
  ring

theorem block (d : Spatial γ P.val) (p : ∀ y, 0 < P y)
    (α : ℝ) (k : ℕ) (i : Fin n) (x : Config n) :
    (∑ j, ∑ l, aBar γ P.val (x i) j l * dd (axis i l) (axis i j) (Wt α k P) x) =
      α * cutoff k x * (rest P i x * landau γ P.val (x i)) +
      Wt α k P x * cBar γ P.val (x i) +
      P.tensor n x * α * ∑ j, ∑ l, error γ k P i j l x := by
  let A := aBar γ P.val (x i)
  let C (j l : Axis) := A j l * (dir (axis i j) (cutoff k) x * (dx l P.val (x i) / P (x i)))
  have r : (∑ j, ∑ l, C l j) = ∑ j, ∑ l, C j l := sum_comm
  have e (j l) : aBar γ P.val (x i) l j * dd (axis i j) (axis i l) (Wt α k P) x =
      α * cutoff k x * rest P i x * (A j l * hess P.val (x i) j l) +
      P.tensor n x * α * (error γ k P i j l x + (C l j - C j l)) := by
    rw [weighted d.toProfile p]
    unfold C A error
    rw [aBar_symm γ _ _ l j]
    ring
  rw [sum_comm]
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [r,sub_self,add_zero,d.nondiv]
  unfold Wt contract A
  rw [← factor P i]
  ring

end Transport

end KacLandau.Hierarchy.Exchange
end

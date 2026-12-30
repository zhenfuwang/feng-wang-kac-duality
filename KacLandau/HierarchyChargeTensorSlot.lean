import KacLandau.HierarchyChargePatch
import KacLandau.HierarchyMollLandau

/-! # Spatial derivatives in a fixed particle slot of a product density -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

namespace Transport

def rest (P : PDF Velocity) (i : Fin n) (x : Config n) :=
  ∏ j ∈ univ.erase i, P (x j)

theorem factor (P : PDF Velocity) (i : Fin n) (x : Config n) :
    rest P i x * P (x i) = P.tensor n x :=
  prod_erase_mul (f := fun j => P (x j)) univ (Finset.mem_univ _)

theorem rest_diff (d : Profile P.val) (i : Fin n) : Differentiable ℝ (rest P i) :=
  by
    unfold rest
    generalize univ.erase i = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s e ih =>
      simp only [prod_insert e]
      have c : Differentiable ℝ (fun x : Config n => P (x j)) := d.diff.comp (differentiable_apply j)
      exact c.fun_mul ih

theorem rest_dir (d : Profile P.val) (i : Fin n) (j : Axis) (x : Config n) :
    dir (axis i j) (rest P i) x = 0 := by
  let z (r : ℝ) := x + r • axis i j
  have b : HasDerivAt z (axis i j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i j)).const_add x
  have e : rest P i ∘ z = fun _ => rest P i x := by
    funext r
    simp only [Function.comp_apply,rest]
    refine prod_congr rfl fun k hk => ?_
    simp [z,axis,(mem_erase.mp hk).1]
  have a := (rest_diff d i (z 0)).hasFDerivAt.comp_hasDerivAt 0 b
  rw [e,show z 0 = x by simp [z]] at a
  exact a.unique (hasDerivAt_const _ _)

theorem dir_slot {g : Velocity → ℝ} (d : Differentiable ℝ g)
    (i : Fin n) (j : Axis) (x : Config n) :
    dir (axis i j) (fun y => g (y i)) x = dx j g (x i) := by
  let L : Config n →L[ℝ] Velocity := ContinuousLinearMap.proj i
  have e (y : Config n) : HasFDerivAt (fun z : Config n => z i) L y := hasFDerivAt_apply _ _
  rw [dir_comp _ _ L e d]
  simp [L,axis,dx]

theorem first (d : Profile P.val) (i : Fin n) (j : Axis) (x : Config n) :
    dir (axis i j) (P.tensor n).val x = rest P i x * dx j P.val (x i) := by
  have c : Differentiable ℝ (fun y : Config n => P (y i)) := d.diff.comp (differentiable_apply i)
  rw [← funext (factor P i),dir_mul _ _ (rest_diff d i) c,rest_dir d,dir_slot d.diff]
  ring

theorem second (d : Profile P.val) (i : Fin n) (j l : Axis) (x : Config n) :
    dd (axis i j) (axis i l) (P.tensor n).val x = rest P i x * hess P.val (x i) j l := by
  have c : Differentiable ℝ (fun y : Config n => dx l P.val (y i)) :=
    (d.dx_diff l).comp (differentiable_apply i)
  rw [← dir_dir _ _ _ (d.tensor_smooth _),funext (first d i l),dir_mul _ _ (rest_diff d i) c,
    rest_dir d,dir_slot (d.dx_diff _),dx_dx _ _ _ d.smooth]
  ring

end Transport

end KacLandau.Hierarchy.Exchange
end

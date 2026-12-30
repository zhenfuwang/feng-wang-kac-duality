import KacLandau.HierarchyChargeCylinder
import KacLandau.HierarchyChargeTensorSlot

/-! # The two divergence identities for localized coefficients -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Cylinder
variable (p : Cylinder γ T f a v n k s b)

theorem hood_one {x : Config n} (y : x ∈ tsupport (cutoff k)) :
    hood n k =ᶠ[𝓝 x] fun _ => 1 := (larger n k).choose_spec.2.2 _ y

include p

theorem row (h : Spatial γ (f t).val) (ht : t ∈ Ioc s T)
    {x : Config (n+1)} (y : x ∈ tsupport (cutoff k)) (i : Index (n+1)) :
    (∑ j, partialAt (basisAt j) (p.A i j) (t,x)) = p.B i t x := by
  rcases i with ⟨r,l⟩
  rw [Fintype.sum_prod_type,p.drift_match t ht _ _ (by rw [(hood_one y).eq_of_nhds]; norm_num)]
  rw [Finset.sum_eq_single r]
  · simp only [partialAt,p.matrix t ht,basisAt]
    refine Eq.trans ?_ (h.divA (x r) l)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show block γ f (r,l) (r,j) t = (fun z => aBar γ (f t).val (z r) l j) by funext; simp [block]]
    rw [Transport.dir_slot (g := fun z => aBar γ (f t).val z l j) (h.da l j),h.dx_a]
  · intro i _ hi
    have z (j : Axis) : block γ f (r,l) (i,j) t = (fun _ => 0) := by funext; simp [block,Ne.symm hi]
    simp [partialAt,p.matrix t ht,z,dir]
  · simp

theorem row_ext (h : Spatial γ (f t).val) (ht : t ∈ Ioc s T)
    {x : Config (n+1)} (y : x ∈ tsupport (cutoff k)) (i : Index (n+1)) :
    (∑ j, partialAt (basisAt j) (p.H i j) (t,x)) = p.B i t x := by
  simp only [(Moll.agree (z := (t,x)) (hood_one y) p.extension basisAt).1]
  exact p.row h ht y i

theorem div_ext (h : Spatial γ (f t).val) (ht : t ∈ Ioc s T)
    {x : Config (n+1)} (y : x ∈ tsupport (cutoff k)) :
    divB basisAt p.B (t,x) = ∑ i, cBar γ (f t).val (x i) := by
  rw [divB,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (h.divB (x i))
  refine Finset.sum_congr rfl fun j _ => ?_
  have d : p.B (i,j) t =ᶠ[𝓝 x] fun z => bBar γ (f t).val (z i) j := by
    filter_upwards [hood_one y] with z hz
    exact p.drift_match t ht _ z (by rw [hz]; norm_num)
  exact Eq.trans (congrArg (fun a : Config (n+1) →L[ℝ] ℝ => a (axis i j))
    (d.fderiv_eq (𝕜 := ℝ))) (Transport.dir_slot (h.db j) i j x)

end Cylinder

end KacLandau.Hierarchy.Exchange
end

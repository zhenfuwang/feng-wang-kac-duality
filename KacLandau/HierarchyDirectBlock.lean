import KacLandau.HierarchyDirectBalance

/-! # Identification of the localized matrix on the active cutoff -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

variable (c : Cylinder γ T f a v n k s B) (h : SmoothSolution γ M f a)
  (mom : HighMoment γ (f 0)) (hs : 0 < s) (sb : s < B) (bt : B ≤ T)

theorem patch_matrix : (c.patch h mom hs sb bt).A = c.H := by rfl

theorem split_form (ht : t ∈ Ioc s T) (x : Config (n+1)) (hx : cutoff k x ≠ 0) :
    Moll.diffusionForm c.H E (t,x) =
      ∑ i : Fin (n+1), form (aBar γ (f t).val (x i))
        (fun j => E (i,j) (t,x)) (fun j => E (i,j) (t,x)) := by
  have y : x ∈ tsupport (cutoff k) := subset_tsupport _ hx
  have u : hood (n+1) k x ≠ 0 := by rw [(Cylinder.hood_one y).eq_of_nhds]; norm_num
  simp only [Moll.diffusionForm,Fintype.sum_prod_type,c.extension _ _ t x u,c.matrix t ht,block,
    form,contract,KacLandau.outer,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Finset.mem_univ,ite_true,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

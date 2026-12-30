import KacLandau.HierarchyDirectBoundary

/-! # The local weighted Dirichlet form and its coordinate integrals -/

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

def sector (γ : ℝ) (P : PDF Velocity) (k : ℕ) (φ : Config n → ℝ)
    (D : Index n → Config n → ℝ) (i : Fin n) (x : Config n) :=
  cutoff k x * curve k (φ x) * form (aBar γ P.val (x i))
    (fun j => D (i,j) x) (fun j => D (i,j) x)

def thermal (γ : ℝ) (P : PDF Velocity) (k : ℕ) (φ : Config n → ℝ)
    (D : Index n → Config n → ℝ) :=
  ∑ i, ∫ x, sector γ P k φ D i x ∂law n P.prob

def entry (γ : ℝ) (P : PDF Velocity) (k : ℕ) (i : Fin n) (j l : Axis) (x : Config n) :=
  P.tensor n x * cutoff k x * aBar γ P.val (x i) j l

theorem entry_bound (p : Spatial γ P.val) (k : ℕ) (i : Fin n) (j l : Axis) :
    Continuous (entry γ P k i j l) ∧ ∃ C : ℝ, ∀ x, ‖entry γ P k i j l x‖ ≤ C := by
  have q : Continuous (entry γ P k i j l) :=
    ((p.toProfile.tensor_smooth n).continuous.mul (cutoff_smooth k).continuous).mul
      ((p.da j l).continuous.comp (continuous_apply _))
  exact ⟨q,HasCompactSupport.exists_bound_of_continuous
    (show HasCompactSupport (entry γ P k i j l) from (cutoff_compact k).mul_left.mul_right) q⟩

theorem sector_eq (p : Spatial γ P.val) (k : ℕ) (m : Measurable φ)
    (d : ∀ i, MemLp (D i) 2 volume) (i : Fin (n+1)) :
    Integrable (sector γ P k φ D i) (law (n+1) P.prob) ∧
    (∫ x, sector γ P k φ D i x ∂law (n+1) P.prob) =
      ∑ j, ∑ l, ∫ x, entry γ P k i j l x * (curve k (φ x) * D (i,j) x) * D (i,l) x := by
  let F (j l : Axis) (x : Config (n+1)) :=
    entry γ P k i j l x * (curve k (φ x) * D (i,j) x) * D (i,l) x
  have a (j l) : Integrable (F j l) := by
    obtain ⟨q,_,r⟩ := entry_bound p k i j l
    obtain ⟨_,c⟩ := (truncation k).bound₂
    exact (Strong.bound_mul (Strong.bound_mul (d (i,j))
      (((truncation k).cont.measurable.comp m).aestronglyMeasurable)
      (fun x => c (φ x))) q.aestronglyMeasurable r).integrable_mul (d (i,l))
  have e : (fun x => P.tensor (n+1) x * sector γ P k φ D i x) =
      fun x => ∑ j, ∑ l, F j l x := by
    funext x
    simp only [sector,form,contract,KacLandau.outer,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold F entry
    ring
  have z (j) := integrable_finsetSum Finset.univ fun l _ => a j l
  rw [← PDF.prob_tensor,PDF.expect,PDF.expect_int,e,integral_finsetSum _ (fun j _ => z j)]
  exact ⟨integrable_finsetSum _ (fun j _ => z j),sum_congr rfl fun j _ =>
    integral_finsetSum _ (fun l _ => a j l)⟩

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

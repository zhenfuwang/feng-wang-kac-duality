import KacLandau.ParabolicSpaceMatrix

/-! # Expansion in the particle and axis basis -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

theorem first_expansion (v : Config n) (D : Config n →L[ℝ] ℝ) :
    D v = ∑ i, coord i v * D (unit i) :=
  (congrArg D (MaxwellMolecules.expansion v).symm).trans (by simp [map_sum])

theorem second_expansion (v : Config n) (H : Config n →L[ℝ] Config n →L[ℝ] ℝ) :
    H v v = ∑ i, ∑ j, coord i v * coord j v * H (unit i) (unit j) := by
  have y : H v = ∑ i, coord i v • H (unit i) :=
    (congrArg H (MaxwellMolecules.expansion v).symm).trans (by simp [map_sum])
  rw [y,_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply,smul_eq_mul,first_expansion v (H (unit i)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

def applyMatrix (A : Index n → Index n → Config n → ℝ) (B : Index n → Config n → ℝ)
    (ψ : Config n → ℝ) (x : Config n) :=
  ∑ i, ((∑ j, A i j x * dir (unit i) (dir (unit j) ψ) x) + B i x * dir (unit i) ψ x)

theorem angular_expansion (γ ε : ℝ) (χ : ℝ → ℝ) (c : CoreTest ψ) (x : Config n) :
    (∑ l : Label n, rate γ ε χ l x * angular l ψ x) =
      applyMatrix (angularEntry γ ε χ) (driftEntry γ ε χ) ψ x := by
  simp only [angular_eq _ _ _ c.two,curvature,second_expansion (firstV _ _),
    first_expansion (secondV _ _) (fderiv ℝ ψ x),mul_add,Finset.mul_sum,Finset.sum_add_distrib,
    applyMatrix,angularEntry,driftEntry,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [dir_dir _ _ _ c.two]
    unfold dd
    ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc]
  rfl

abbrev mainMatrix (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Index n) :=
  matrix γ ε χ (fun _ => 1) i j

theorem regularized_expansion (γ ε : ℝ) (χ : ℝ → ℝ) (c : CoreTest ψ) (x : Config n) :
    regularized γ ε χ n ψ x =
      applyMatrix (mainMatrix γ ε χ) (driftEntry γ ε χ) ψ x := by
  have e : regularized γ ε χ n ψ x = (∑ l : Label n, rate γ ε χ l x * angular l ψ x) +
      ε * laplacian ψ x := by
    rw [regularized_angular _ _ _ c.two]
    simp only [rate,div_mul_eq_mul_div,mul_assoc]
  have l : laplacian ψ x = ∑ i : Index n, dir (unit i) (dir (unit i) ψ) x := by
    simp only [Fintype.sum_prod_type,dir_dir _ _ _ c.two]
    rfl
  rw [e,angular_expansion _ _ _ c,l]
  simp only [applyMatrix,mainMatrix,matrix,one_mul,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.mul_sum]
  ring

end KacLandau.Parabolic.Interior
end

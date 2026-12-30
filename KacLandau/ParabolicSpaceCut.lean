import KacLandau.ParabolicSpaceExpansion
import KacLandau.ParabolicSpaceDifferentiate

/-! # Spatial localization of the stationary equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {A : Index n → Index n → Config n → ℝ}
    {F : Index n → Config n → ℝ} {κ : ℝ}

variable {B : Index n → Config n → ℝ} {θ : Config n → ℝ}

def extra (A : Index n → Index n → Config n → ℝ) (B : Index n → Config n → ℝ)
    (θ : Config n → ℝ) (i : Index n) (x : Config n) :=
  θ x * B i x + ∑ j, (A i j x + A j i x) * dir (unit j) θ x

theorem extra_test (c : CoreTest θ) (s : ∀ i j, ContDiff ℝ ∞ (A i j))
    (r : ∀ i, ContDiff ℝ ∞ (B i)) (i : Index n) : CoreTest (extra A B θ i) := by
  refine ⟨(c.smooth.mul (r i)).add (ContDiff.sum fun j _ =>
    ((s i j).add (s j i)).mul (c.der _).smooth),?_⟩
  refine HasCompactSupport.intro c.compact fun x hx => ?_
  have d (v : Config n) : dir v θ x = 0 := by
    unfold dir
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ θ)
      (fun h => hx (tsupport_fderiv_subset ℝ h))]
    rfl
  simp [extra,d,image_eq_zero_of_notMem_tsupport hx]

theorem product_expansion (A : Index n → Index n → Config n → ℝ) (B : Index n → Config n → ℝ)
    (c : CoreTest θ) (d : CoreTest ψ) (x : Config n) :
    applyMatrix A B (fun y => θ y * ψ y) x =
      applyMatrix A B θ x * ψ x +
        ∑ i, ((∑ j, A i j x * θ x * dir (unit i) (dir (unit j) ψ) x)
          + extra A B θ i x * dir (unit i) ψ x) := by
  have eq (i j : Index n) : A i j x *
      dir (unit i) (dir (unit j) (fun y => θ y * ψ y)) x =
      A i j x * dir (unit i) (dir (unit j) θ) x * ψ x +
      A i j x * θ x * dir (unit i) (dir (unit j) ψ) x +
      A i j x * dir (unit j) θ x * dir (unit i) ψ x +
      A i j x * dir (unit i) θ x * dir (unit j) ψ x := by
    rw [dir_dir _ _ _ (c.two.mul d.two),dd_mul _ _ _ c.two d.two,
      dir_dir _ _ _ c.two,dir_dir _ _ _ d.two]
    ring
  have sw : (∑ i, ∑ j, A i j x * dir (unit i) θ x * dir (unit j) ψ x) =
      ∑ i, ∑ j, A j i x * dir (unit j) θ x * dir (unit i) ψ x := Finset.sum_comm
  have e (i : Index n) :
      B i x * dir (unit i) (fun y => θ y * ψ y) x =
        B i x * dir (unit i) θ x * ψ x + θ x * B i x * dir (unit i) ψ x := by
    rw [dir_mul _ _ c.diff d.diff]
    ring
  simp only [applyMatrix,eq,e,extra,add_mul,Finset.sum_add_distrib,Finset.sum_mul,sw]
  ring

theorem split_terms (u : Config n → ℝ) (A : Index n → Index n → Config n → ℝ)
    (F : Index n → Config n → ℝ) (p : Localized u) (f : ∀ i, Localized (F i))
    (d : CoreTest ψ) (s : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    (∫ x, ∑ i, ((∑ j, A i j x * u x * dir (unit i) (dir (unit j) ψ) x)
      + F i x * dir (unit i) ψ x)) =
      ∑ i, ((∑ j, ∫ x, A i j x * u x * dir (unit i) (dir (unit j) ψ) x)
        + ∫ x, F i x * dir (unit i) ψ x) := by
  have l (i j) := pair_int (p.mul (s i j)) ((d.der (unit j)).der (unit i))
  have b (i) := pair_int (f i) (d.der (unit i))
  have a (i) := integrable_finsetSum Finset.univ (fun j _ => l i j)
  erw [integral_finsetSum Finset.univ (fun i _ => (a i).add (b i))]
  simp only [Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (a i) (b i),integral_finsetSum Finset.univ (fun j _ => l i j)]

end KacLandau.Parabolic.Interior
end

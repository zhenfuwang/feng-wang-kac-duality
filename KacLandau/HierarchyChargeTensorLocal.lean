import KacLandau.HierarchyChargeTensorPoint

/-! # Identification on the support and vanishing of the adjoint outside it -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

variable {A : Index n → Index n → ℝ → Config n → ℝ}
    {B : Index n → ℝ → Config n → ℝ} {W Q : ℝ × Config n → ℝ}

namespace Transport

theorem vanish {u : Config n → ℝ} {x : Config n} (z : x ∉ tsupport u) :
    (∀ v, dir v u x = 0) ∧ (∀ v w, dd v w u x = 0) := by
  have y : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => z (tsupport_fderiv_subset ℝ h))
  have b : fderiv ℝ (fderiv ℝ u) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => z (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h)))
  simp [dir,dd,y,b]

theorem outside {x : Config n} {k : ℕ} {α : ℝ}
    (weight : ∀ y, W (t,y) = α * cutoff k y * P.tensor n y)
    (z : x ∉ tsupport (cutoff k)) : x ∉ tsupport (fun y => W (t,y)) := by
  apply mt _ z
  apply closure_mono
  intro y hy
  contrapose! hy
  apply Function.notMem_support.mpr
  simp [weight,Function.notMem_support.mp hy]

theorem point (h : SmoothSolution γ M f a) (ht : 0 < t)
    (hp : ∀ y, 0 < f t y) (k : ℕ) (s b : ℝ) (r : Second basisAt T W)
    (ca : ∀ i j, Coefficient (basisAt j) (A i j)) (cb : ∀ i, Coefficient (basisAt i) (B i))
    (matrix : ∀ x ∈ tsupport (cutoff k : Config n → ℝ), ∀ i j : Index n, A i j t x =
      if i.1 = j.1 then aBar γ (f t).val (x i.1) i.2 j.2 else 0)
    (drift : ∀ x ∈ tsupport (cutoff k : Config n → ℝ),
      divB basisAt B (t,x) = ∑ i, cBar γ (f t).val (x i))
    (row : ∀ x ∈ tsupport (cutoff k : Config n → ℝ), ∀ i,
      (∑ j, partialAt (basisAt j) (A i j) (t,x)) = B i t x)
    (weight : ∀ x, W (t,x) = ramp s b t * cutoff k x * (f t).tensor n x)
    (time : ∀ x, Q (t,x) = window s b t * cutoff k x * (f t).tensor n x +
      ramp s b t * cutoff k x * tensorDot n (f t).val (a t) x) (x : Config n) :
    testDiv basisAt A B W (t,x) - Q (t,x) =
      (f t).tensor n x * (ramp s b t * (∑ i, ∑ j, ∑ l, error γ k (f t) i j l x) -
        window s b t * cutoff k x) := by
  have d (i : Index n) (v : probeDir (basisAt i) W (t,x) ≠ 0) :
      (∑ j, partialAt (basisAt j) (A i j) (t,x)) = B i t x := by
    refine row x (Classical.byContradiction fun z => v ((vanish (outside weight z)).1 _)) i
  rw [testDiv_expansion r ca cb _ d]
  by_cases z : x ∈ tsupport (cutoff k)
  · exact tensor_transport h ht hp k _ _ x (matrix x z) (drift x z) weight (time x)
  have y := vanish (outside weight z)
  have c := vanish z
  have u : cutoff k x = 0 := image_eq_zero_of_notMem_tsupport z
  simp only [hessTest,y.2]
  simp [error,c.1,c.2,weight,time,u]

end Transport

end KacLandau.Hierarchy.Exchange
end

import KacLandau.HierarchyDrift
import KacLandau.HierarchyGradient

/-! # The complete weighted adjoint of an interacting pair -/

noncomputable section
namespace KacLandau.Hierarchy.Rows
variable {R : ℕ}

def weightedEdge (γ : ℝ) (P : PDF Velocity) (i j : Fin R) (U : Config R → ℝ) (x : Config R) :=
  U x * ratio γ P (x i,x j) +
  (∑ k, (2 * relGrad i j U x k) * drift γ (x i - x j) k) +
  ∑ k, ∑ l, (relHess i j U x k l * diffusion γ (x i - x j) k l +
    (2 * relGrad i j U x l) * cross γ P k l (x i,x j) +
    (-2 * relGrad i j U x l) * cross γ P k l (x j,x i))

def adjoint (γ : ℝ) (f : Curve) (a : ScalarField) (p q : Fin R) (U : ℝ → Config R → ℝ) :
    Weights R
  | .edge i j => if i = j then fun _ _ => 0 else fun t => weightedEdge γ (f t) i j (U t)
  | .kernel => fun t x => U t x * directedKernel γ (f t) (a t) (x p,x q)
  | .score => fun t x => U t x * score (f t) (a t) (x p)

end KacLandau.Hierarchy.Rows
end

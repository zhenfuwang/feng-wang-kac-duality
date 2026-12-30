import KacLandau.HierarchyPhysicalUniqueness

/-! # Distributional equations on compact product tests -/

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

namespace Physical


def ProductEquation (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  ∀ n, ∀ η ξ : ℝ → ℝ, AbsolutelyContinuousOnInterval η 0 T →
    (∀ᵐ t ∂times T, HasDerivAt η (ξ t) t) →
    (∃ δ > 0, ∀ t ≤ δ, η t = 0 ∧ ξ t = 0) →
    (∃ B, ∀ t, ‖ξ t‖ ≤ B) →
    ∀ g : Factors (n+1), (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    let ψ := (product g).val
    Trace.Ramps T (fun t => ∫ x, η t * v (n+1) t x * ψ x)
      (fun t => η t * functional γ f a v n t (fun x => ψ x / (f t).tensor (n+1) x) +
        action basisAt (fun i j => block γ f i j t) 0
          (fun x => (∑ l, cBar γ (f t).val (x l)) * (η t * v (n+1) t x) + ξ t * v (n+1) t x)
          (fun x => η t * v (n+1) t x) ψ) 0

end Physical

end KacLandau.Hierarchy.Exchange
end

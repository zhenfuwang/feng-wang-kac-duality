import KacLandau.HierarchyChargeLocal

/-! # Local linear equations with the physical diffusion matrix

The upper time strip may be cut off smoothly below s. The bounded
elliptic extension only needs to agree on a larger compact set.
The forcing is specified on the moving product space.
-/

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

def block (γ : ℝ) (f : Curve) (i j : Index n) (t : ℝ) (x : Config n) :=
  if i.1 = j.1 then aBar γ (f t).val (x i.1) i.2 j.2 else 0

def hood (n k : ℕ) := (larger n k).choose

structure Cylinder (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (n k : ℕ) (s b : ℝ) where
  κ : ℝ
  C : ℝ≥0
  U : ℝ → Config (n+1) → ℝ
  A : Index (n+1) → Index (n+1) → ℝ → Config (n+1) → ℝ
  H : Index (n+1) → Index (n+1) → ℝ → Config (n+1) → ℝ
  B : Index (n+1) → ℝ → Config (n+1) → ℝ
  G : ℝ → Config (n+1) → ℝ
  g : ℝ → Config (n+1) → ℝ
  positive : 0 < κ
  state : LocalField T U
  product : ∀ i j, LocalField T (fun t x => A i j t x * U t x)
  rhs : LocalField T G
  exchange : LocalField T g
  equation : Equation basisAt T A 0 G U
  agree : ∀ᵐ t ∂times T, s < t → U t =ᵐ[volume] v (n+1) t
  matrix : ∀ t ∈ Ioc s T, ∀ i j, A i j t = block γ f i j t
  extension : ∀ i j t x, hood (n+1) k x ≠ 0 → H i j t x = A i j t x
  lip : ∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (H i j t)
  elliptic : ∀ᵐ t ∂times T, Elliptic κ (fun i j => H i j t)
  coeff : ∀ i j, Coefficient (basisAt j) (H i j)
  drift : ∀ i, Coefficient (basisAt i) (B i)
  drift_match : ∀ t ∈ Ioc s T, ∀ i x, hood (n+1) k x ≠ 0 →
    B i t x = bBar γ (f t).val (x i.1) i.2
  scalar : ∀ t ∈ Ioc s T, ∀ x ∈ tsupport (cutoff k),
    G t x = g t x + (∑ i, cBar γ (f t).val (x i)) * U t x
  forcing : ∀ᵐ t ∂times T, s < t → ∀ ψ : Config (n+1) → ℝ, Measurable ψ →
    (∃ D, ∀ x, ‖ψ x‖ ≤ D) →
    (∫ x, cutoff k x * ψ x * g t x ∂law (n+1) (f t).prob) =
      source γ (f t) (a t) (v (n+1) t) (fun x => cutoff k x * ψ x) (v (n+1+2) t)
  probe : Probe (basisAt (n := n+1)) T (densityTest f k s b) (densityTime f a k s b)
  second : Second (basisAt (n := n+1)) T (densityTest f k s b)

end KacLandau.Hierarchy.Exchange
end

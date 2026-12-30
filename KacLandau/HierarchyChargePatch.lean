import KacLandau.HierarchyChargeRamp
import KacLandau.HierarchyMollIdentity

/-!
# A local distributional formulation for the energy argument

The PDE is tested on compact C² functions and time ramps, with a zero
terminal trace. The last two conditions identify *linear* pairings:
the localized forcing against arbitrary bounded functions, and the
adjoint of the moving weight against arbitrary L² functions. There
is no unknown gradient, time derivative or energy inequality in the data.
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

def shellLinear (γ : ℝ) (k : ℕ) (P : PDF Velocity) (φ : Config n → ℝ) :=
  ∑ i, ∑ j, ∑ l, ∫ x, φ x * aBar γ P.val (x i) j l *
    (dd (axis i j) (axis i l) (cutoff k) x +
      2 * dir (axis i j) (cutoff k) x * (dx l P.val (x i) / P (x i))) ∂law n P.prob

abbrev Index (n : ℕ) := Fin n × Axis
def basisAt (i : Index n) := axis i.1 i.2

def window (s b : ℝ) := (Ioc s b).indicator (fun _ => (1:ℝ))

structure Patch (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (n k : ℕ) (s b : ℝ) where
  κ : ℝ
  C : ℝ≥0
  U : ℝ → Config (n+1) → ℝ
  A : Index (n+1) → Index (n+1) → ℝ → Config (n+1) → ℝ
  F : Index (n+1) → ℝ → Config (n+1) → ℝ
  B : Index (n+1) → ℝ → Config (n+1) → ℝ
  G : ℝ → Config (n+1) → ℝ
  g : ℝ × Config (n+1) → ℝ
  W : ℝ × Config (n+1) → ℝ
  Q : ℝ × Config (n+1) → ℝ
  eqn : Local basisAt T κ C A F G U
  matrix : ∀ i j, Coefficient (basisAt j) (A i j)
  drift : ∀ i, Coefficient (basisAt i) (B i)
  probe : Probe basisAt T W Q
  flux : ∀ i, SpatialProbe (basisAt i) T (testFlux basisAt A B W i)
  scalar : MemLp g 2 (space (n+1) T)
  localize : ∀ᵐ z ∂space (n+1) T, OnProbe basisAt A F B G U g W z
  weight : ∀ᵐ z ∂space (n+1) T,
    W z = ramp s b z.1 * cutoff k z.2 * (f z.1).tensor (n+1) z.2
  agree : ∀ᵐ t ∂times T, ∀ᵐ x : Config (n+1),
    U t x = v (n+1) t x ∨ (W (t,x) = 0 ∧ testDiv basisAt A B W (t,x) = Q (t,x))
  forcing : ∀ᵐ t ∂times T, ∀ ψ : Config (n+1) → ℝ, Measurable ψ →
    (∃ D, ∀ x, ‖ψ x‖ ≤ D) →
    (∫ x, W (t,x) * ψ x * g (t,x)) =
      ramp s b t * source γ (f t) (a t) (v (n+1) t)
        (fun x => cutoff k x * ψ x) (v (n+1+2) t)
  transport : ∀ᵐ t ∂times T, ∀ φ : Config (n+1) → ℝ, Measurable φ →
    MemLp φ 2 (law (n+1) (f t).prob) →
    (∫ x, (testDiv basisAt A B W (t,x) - Q (t,x)) * φ x) =
      ramp s b t * shellLinear γ k (f t) φ -
      window s b t * ∫ x, cutoff k x * φ x ∂law (n+1) (f t).prob

def Distribution (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (n : ℕ) :=
  ∀ k s b, 0 < s → s < b → b ≤ T → Nonempty (Patch γ T f a v n k s b)

end KacLandau.Hierarchy.Exchange
end

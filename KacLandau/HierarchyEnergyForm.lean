import KacLandau.HierarchyEnergyDual

/-! # Weak equations on a positive strip in square-root coordinates

The spatial test space can be different for each strip and level.
The gradient variable is supplied separately so the theorem also
applies to weak spatial gradients. In the lifted coordinates the
variation of the density cancels half the weight derivative.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t A : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

open Difference
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Directions (n : ℕ) := Fin n → Config n → Vec

def diffusionForm (γ : ℝ) (μ : Measure Velocity) :
    {n : ℕ} → Directions n → Directions n → ℝ
  | 0, _, _ => 0
  | k+1, G, H =>
      ∑ i, ∫ z : (Velocity × Velocity) × Config k,
        form (diffusion γ (z.1.1 - z.1.2))
          (slotGradient G i z.1.1 z.2)
          (slotGradient H i z.1.1 z.2) -
        form (diffusion γ (z.1.1 - z.1.2))
          (slotGradient G i z.1.2 z.2)
          (slotGradient H i z.1.1 z.2)
        ∂(μ.prod μ).prod (law k μ)

def transportForm (γ : ℝ) (P : PDF Velocity) {n : ℕ} (u : Config n → ℝ) (H : Directions n) :=
  ∑ i, ∫ x, u x * (form (aBar γ P.val (x i))
      (fun j => grad P.val (x i) j / P (x i)) (H i x) -
    dot (bBar γ P.val (x i)) (H i x)) ∂law n P.prob

def liftedRate (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)
    {n : ℕ} (u : Config n → ℝ) (v : Config (n+2) → ℝ) (G : Directions n) (ψ : Config n → ℝ) (H : Directions n) :=
  diffusionForm γ P.prob G H + n * samePair P.prob (directedKernel γ P a) u ψ +
    √(((n:ℝ)+1)*(n+2)) * higherLevel P.prob (directedKernel γ P a) ψ v +
    (transportForm γ P ψ G - transportForm γ P u H) / 2


theorem liftedRate_eq (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)
    (u : Config n → ℝ) (d : Config (n+2) → ℝ) (ψ : Config n → ℝ) :
    liftedRate γ P a u d (spatialGradient u) ψ (spatialGradient ψ) =
      weakRate γ P a u d ψ - weightVariation P a u ψ / 2 := by
  have g : diffusionForm γ P.prob (spatialGradient u) (spatialGradient ψ) =
      gradientPair γ P.prob u ψ := by cases n <;> rfl
  rw [liftedRate,weakRate,g]
  unfold transportPair transportForm
  ring

theorem liftedRate_self (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)
    (u : Config n → ℝ) (d : Config (n+2) → ℝ) (G : Directions n) :
    liftedRate γ P a u d G u G =
      production γ P.prob (directedKernel γ P a) u d G := by
  have g : diffusionForm γ P.prob G G = gradientTerm γ P.prob G := by cases n <;> rfl
  have e : samePair P.prob (directedKernel γ P a) u u =
    sameLevel P.prob (directedKernel γ P a) u := by cases n <;> rfl
  rw [liftedRate,production,g,e,sub_self,zero_div,add_zero]

/-- A weak solution in the variational class on a closed positive strip.
The map W represents tests divided by the square root of the product law.
Only constancy of their weighted norms is needed. The velocity arguments
of all tests and gradients are in the original physical coordinates. -/
structure WeakStrip (γ δ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (n : ℕ)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  W : ℝ → V → Config n → ℝ
  grad : ℝ → V → Directions n
  U : ℝ → V
  R : ℝ → V →L[ℝ] ℝ
  tests : ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ w,
    MemLp (W t w) 2 (law n (f t).prob) ∧
    normSq (f t).prob (W t w) = normSq (f T).prob (W T w)
  repr : ∀ᵐ t ∂volume.restrict (Ioc δ T), W t (U t) = v n t
  diffusion : ∀ᵐ t ∂volume.restrict (Ioc δ T), FiniteGradient γ (f t).prob (grad t (U t))
  state : MemLp U 2 (volume.restrict (Ioc δ T))
  rate : MemLp R 2 (volume.restrict (Ioc δ T))
  spatial : ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ w,
    R t w = liftedRate γ (f t) (a t) (v n t) (v (n+2) t) (grad t (U t)) (W t w) (grad t w)
  equation : ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ w,
    testPair f v n (W t w) t = -(∫ s in Ioc t T, R s w)

end KacLandau.Hierarchy.Bridge
end

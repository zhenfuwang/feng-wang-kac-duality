import KacLandau.HierarchyMollInterior
import KacLandau.HierarchyChargePatch

/-! # Constructing the localized distributional patch from a linear equation

The hypotheses on the source and transport use the original fields.
All cutoff terms in the localized equation are computed by the product rule.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Bridge.Moll Barrier

variable {γ T κ : ℝ} {C : ℝ≥0} {f : Curve} {a : ScalarField} {v : Levels}
    {n k : ℕ} {s b : ℝ}
    {G g U : ℝ → Config (n+1) → ℝ}
    {A H : Index (n+1) → Index (n+1) → ℝ → Config (n+1) → ℝ}
    {χ : Config (n+1) → ℝ} {B : Index (n+1) → ℝ → Config (n+1) → ℝ}
    {W Q : ℝ × Config (n+1) → ℝ}

set_option maxHeartbeats 600000 in
def Patch.of_equation (q : Equation basisAt T A 0 G U)
    (d : ContDiff ℝ 2 χ) (kχ : HasCompactSupport χ)
    (p : LocalField T U)
    (mat : ∀ i j, LocalField T (fun t x => A i j t x * U t x))
    (j : LocalField T G) (l : LocalField T g) (tp : 0 < T) (kp : 0 < κ)
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x)
    (lip : ∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (H i j t))
    (ell : ∀ᵐ t ∂times T, Elliptic κ (fun i j => H i j t))
    (c : ∀ i j, Coefficient (basisAt j) (H i j)) (bc : ∀ i, Coefficient (basisAt i) (B i))
    (w : Probe basisAt T W Q) (r : Second basisAt T W)
    (cover : ∀ᵐ z ∂space (n+1) T, active W Q z → χ =ᶠ[𝓝 z.2] (fun _ => 1))
    (drift : ∀ᵐ z ∂space (n+1) T, active W Q z → ∀ i,
      (∑ m, partialAt (basisAt m) (A i m) z) = B i z.1 z.2)
    (src : ∀ᵐ z ∂space (n+1) T, W z ≠ 0 →
      G z.1 z.2 = g z.1 z.2 + divB basisAt B z * U z.1 z.2)
    (weight : ∀ᵐ z ∂space (n+1) T,
      W z = ramp s b z.1 * cutoff k z.2 * (f z.1).tensor (n+1) z.2)
    (ag : ∀ᵐ t ∂times T, ∀ᵐ x : Config (n+1),
      U t x = v (n+1) t x ∨ W (t,x) = 0 ∧ testDiv basisAt H B W (t,x) = Q (t,x))
    (forcing : ∀ᵐ t ∂times T, ∀ ψ : Config (n+1) → ℝ, Measurable ψ →
      (∃ D, ∀ x, ‖ψ x‖ ≤ D) →
      (∫ x, W (t,x) * ψ x * g t x) =
        ramp s b t * source γ (f t) (a t) (v (n+1) t)
          (fun x => cutoff k x * ψ x) (v (n+1+2) t))
    (transport : ∀ᵐ t ∂times T, ∀ φ : Config (n+1) → ℝ, Measurable φ →
      MemLp φ 2 (law (n+1) (f t).prob) →
      (∫ x, (testDiv basisAt H B W (t,x) - Q (t,x)) * φ x) =
        ramp s b t * shellLinear γ k (f t) φ -
        window s b t * ∫ x, cutoff k x * φ x ∂law (n+1) (f t).prob) :
    Patch γ T f a v n k s b := by
  have z := local_data extA c bc r cover drift src
  refine ⟨κ,C,(fun t x => χ x * U t x),H,cutFirst basisAt A χ U,B,
    cutSource basisAt A χ G U,fun y => χ y.2 * g y.1 y.2,W,Q,
    q.localize d kχ p mat j tp kp extA lip ell,c,bc,w,w.test_flux r c bc,
    (l.on_compact _ d.continuous kχ).lp,z.1,weight,?_,?_,transport⟩
  · filter_upwards [ag,Measure.ae_ae_of_ae_prod z.2.2] with t a₁ b₁
    filter_upwards [a₁,b₁] with x a₂ b₂
    exact b₂.elim (fun e => a₂.imp_left (fun l => e.trans l)) Or.inr
  · filter_upwards [forcing,Measure.ae_ae_of_ae_prod cover] with t ht ct
    intro ψ m bψ
    refine Eq.trans (integral_congr_ae ?_) (ht ψ m bψ)
    filter_upwards [ct] with x cx
    by_cases h : W (t,x) = 0
    · simp [h]
    have qx : χ x = 1 := (cutoff_unit (cx (.inl (subset_tsupport _ h)))).1
    rw [qx,one_mul]
end KacLandau.Hierarchy.Exchange
end

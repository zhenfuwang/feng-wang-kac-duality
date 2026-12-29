import KacLandau.HierarchyLocalEquation

/-! # The fixed-time identity needed for a local terminal test -/

noncomputable section
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Rows

def PatchIdentity (γ : ℝ) (f : Curve) (a : ScalarField)
    (W : ∀ N, ℝ → Test (Config N)) (k : ℕ) (B : ℝ) : Prop :=
  ∀ {R N : ℕ} {p q : Fin R} {S : Labels R} {t : ℝ},
    Reference γ f a → -3 ≤ γ → γ ≤ 1 → 0 < t → 0 < B →
    p ∉ S → q ∉ S → p ≠ q → S = prefixSet S.card R → R ≤ N →
    (∀ (ρ : Perm N) x, W N t (x ∘ ρ) = W N t x) →
    ∀ (g : Factors S.card) (P : PDF Velocity),
      (∀ i, Profile (g i).val) → Profile P.val →
      ∀ U : ℝ → Config R → ℝ, SmoothTest U →
      (∀ x, U t x * (f t).tensor R x = product (mix (extend g P R) S (f t)) x) →
      Contractions γ (extend g P N) (W N) f a (prefixSet S.card N) t
        (unnormalize k B (contractions f (Rows.adjoint γ f a p q U) p q S
          (unscaled f (physical k B W) N)) t)

end KacLandau.Hierarchy.Bridge
end

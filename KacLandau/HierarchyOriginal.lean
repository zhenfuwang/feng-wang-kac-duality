import KacLandau.HierarchySpatial
import KacLandau.HierarchyZeroTrace

/-! # The weak hierarchy and the final data

At order zero the scalar trace is the product mean. At positive orders
the localized equation and all weak terminal data follow from the same
finite spatial identities. Extraction starts with the backward equation
and uses only the uniform Hilbert bounds.
-/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}


theorem original_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧
        (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) ∧
        ∀ n, 0 < n → LocalLimit γ T f a v n := by
  have reg := (h.reference moment).toRegular
  obtain ⟨W,y,_,cap⟩ := dual_cap reg h.lower h.upper T k c bp bd
  refine ⟨W,y,fun ρ mono => ?_⟩
  obtain ⟨θ,v,q,sp,j,vc,d⟩ := joint_extraction reg
    (fun n i => Compactness.scaled f (physical k B W) n (ρ i)) (fun n i => cap n (ρ i))
  have w : TestsLimit f T (physical k B W) (ρ ∘ θ) v := d
  have b : bounded f T v := fun n => ⟨_,vc n⟩
  have s : PatchIdentity γ f a W k B := spatial_identity
  exact ⟨θ,v,q,w,sp,j,vc,s.zero_trace h info moment z c bp bd y (mono.comp q) w b cap,
    s.local_limit h info moment z c bp bd y (mono.comp q) w b cap⟩

end KacLandau.Hierarchy.Bridge
end

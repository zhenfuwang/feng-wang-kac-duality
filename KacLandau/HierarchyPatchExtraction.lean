import KacLandau.HierarchyPatchPairing

/-! # Extraction for the actual signed dual without concentration

Choose the symmetric backward representatives directly, upgrade their
measurability, and extract a common subsequence at all levels. Every
refining subsequence admits a further extraction with the same conclusions.
The only finite identity input concerns a single positive time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality
variable {T γ M B A : ℝ} {f : Curve} {a : ScalarField} {k : ℕ}
    {v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem dual_cap (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1) (T : ℝ)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      (∀ N, Measurable (fun z : ℝ × Config N => W N (min z.1 T) z.2)) ∧
      ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) (B^k) := by
  choose V sy rep using fun N t => volume_backward_limit γ (T-t)
    (observable k c bp bd N) (observable_symm k c bp bd N)
  have u : IsDual γ T (observable k c bp bd) V := fun N => ⟨sy N,rep N⟩
  choose W r s _ m using fun N => Version.symmetric_version (u N).2 lo hi (u N).1
  have q : IsDual γ T (observable k c bp bd) W := fun N => ⟨s N,r N⟩
  exact ⟨W,q,m,fun n N => physical_cap T f k bp q n N
    (Version.lift_scaled h k B n N (W := W) (m N))⟩

structure LocalLimit (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (n : ℕ) : Prop where
  products : ∀ g : Factors n, (∀ i, Profile (g i).val) → ∀ {δ L : ℝ},
    0 < δ → δ < T → 0 < L →
    (∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) →
    ∃ Z, PatchRate γ δ T f a g v Z ∧ WeakTrace δ T (Trace.productPair v g) Z
  terminal : ∀ g : Lp ℝ 2 (law n (f T).prob),
    Tendsto (fun t => ∫ x, (√((f t).tensor n x) * v n t x) *
      (√((f T).tensor n x) * g x)) (terminalFilter T) (𝓝 0)
  moving : ∀ ψ : Config n → ℝ, Measurable ψ →
    ∀ D : ℝ, (∀ x, ‖ψ x‖ ≤ D) → Tendsto (testPair f v n ψ) (terminalFilter T) (𝓝 0)

theorem PatchIdentity.local_limit (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (n : ℕ) (hn : 0 < n) : LocalLimit γ T f a v n := by
  have reg := (h.reference moment).toRegular
  have e := split.traces h info moment z c bp bd dual growth w b cap hn
  exact ⟨fun g m _ _ => split.weak_trace h info moment z c bp bd dual growth w b cap hn g m,
    e.weak_terminal reg z b,fun _ me _ d => e.test_pair reg z b me d⟩

theorem patch_extraction (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (identities : ∀ V, PatchIdentity γ f a V k B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧
        ∀ n, 0 < n → LocalLimit γ T f a v n := by
  have reg := (h.reference moment).toRegular
  obtain ⟨W,y,_,cap⟩ := dual_cap reg h.lower h.upper T k c bp bd
  refine ⟨W,y,fun ρ mono => ?_⟩
  obtain ⟨θ,v,q,sp,j,vc,d⟩ := joint_extraction reg
    (fun n i => Compactness.scaled f (physical k B W) n (ρ i)) (fun n i => cap n (ρ i))
  have w : TestsLimit f T (physical k B W) (ρ ∘ θ) v := d
  exact ⟨θ,v,q,w,sp,j,vc,PatchIdentity.local_limit (identities W) h info moment z c bp bd y
    (mono.comp q) w (fun n => ⟨_,vc n⟩) cap⟩

end KacLandau.Hierarchy.Bridge
end

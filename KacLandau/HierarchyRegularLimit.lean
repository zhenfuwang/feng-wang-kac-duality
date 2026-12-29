import KacLandau.HierarchySliceTrace

/-! # The limit obtained from the finite hierarchy

One subsequence gives the mixed limits, the scalar trace at level zero,
the distributional equations on positive cylinders and weakly continuous
slices in the moving Hilbert spaces. The actual lifted representative
vanishes at the terminal time at every positive level.
-/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}


theorem regular_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧
        (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) ∧
        ∀ n, 0 < n → LocalLimit γ T f a v n ∧
          Interior γ T f a v (physical k B W) (ρ ∘ θ) n ∧
          ∃ F : ℝ × Config n → ℝ, SlicesAt f T v (physical k B W) (ρ ∘ θ) (B^k) F ∧
            (fun x => F (T,x)) =ᵐ[volume] 0 ∧
            ∀ τ ∈ Ioc 0 T, ∀ g : Lp ℝ 2 (law n (f τ).prob),
              ContinuousWithinAt (fun t => ∫ x, F (t,x) * (√((f τ).tensor n x) * g x))
                (Ioc 0 T) τ := by
  have reg := (h.reference moment).toRegular
  obtain ⟨W,y,_,cap⟩ := dual_cap reg h.lower h.upper T k c bp bd
  refine ⟨W,y,fun ρ mono => ?_⟩
  obtain ⟨θ,v,q,sp,j,vc,d⟩ := joint_extraction reg
    (fun n i => Compactness.scaled f (physical k B W) n (ρ i)) (fun n i => cap n (ρ i))
  have w : TestsLimit f T (physical k B W) (ρ ∘ θ) v := d
  have b : bounded f T v := fun n => ⟨_,vc n⟩
  have s : PatchIdentity γ f a W k B := spatial_identity
  refine ⟨θ,v,q,w,sp,j,vc,s.zero_trace h info moment z c bp bd y (mono.comp q) w b cap,
    fun n hn => ?_⟩
  have l := s.local_limit h info moment z c bp bd y (mono.comp q) w b cap n hn
  have i := regular_products h info moment c bp bd y (mono.comp q) w b cap hn
  obtain ⟨F,r⟩ := i.slices reg w (cap n) (vc n) (finite_slice_bound f k bp y _ n)
  refine ⟨l,i,F,r,r.terminal i reg z l,fun τ ht g => ?_⟩
  exact r.continuous i reg ht
    (lift_slice f (fun _ => g) τ (Lp.stronglyMeasurable _).measurable (Lp.memLp _))
    (ae_of_all _ fun x hx => by simp only [hx,Real.sqrt_zero,zero_mul])

end KacLandau.Hierarchy.Bridge
end

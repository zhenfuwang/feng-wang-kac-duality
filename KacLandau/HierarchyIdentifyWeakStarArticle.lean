import KacLandau.HierarchyIdentifyWeakStarScale

/-! # Proposition 2.3 from the finite equations and Lemma 4.5 -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


open Duality
variable {φ : Velocity → ℝ} {B : ℝ}

/-- The binomial and power normalizations both work for every positive order. -/
theorem all_correlations (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ n [Nonempty (Fin n)], WeakStarZero T (fun t => law n (f t).prob)
        (Compactness.scaled f (physical k B W) n) ∧
        WeakStarZero T (fun t => law n (f t).prob)
          (fun N t x => √((N:ℝ)^n) * correlation n (f t).prob (signed k B (W N t)) x) := by
  obtain ⟨W,y,_,cap⟩ := dual_cap (h.reference mom).toRegular h.lower h.upper T k c bp bd
  refine ⟨W,y,fun n hn => ?_⟩
  have w := weak_star h info mom tp c bp bd y cap n (Fin.pos_iff_nonempty.mpr hn)
  exact ⟨w,power_scale w⟩

/-- The two scalar-pairing limits in the paper, with no particle ensemble or
concentration bound as an input. -/
theorem _root_.KacLandau.Article.proposition_2_3_hierarchy
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      WeakStarZero T (fun t => law 1 (f t).prob)
        (fun N t => correlation 1 (f t).prob (signed k B (W N t))) ∧
      WeakStarZero T (fun t => law 2 (f t).prob)
        (fun N t x => (N:ℝ) * correlation 2 (f t).prob (signed k B (W N t)) x) := by
  obtain ⟨W,y,u⟩ := all_correlations h info mom tp k c bp bd
  exact ⟨W,y,first_scale (u 1).1,second_scale (u 2).1⟩

end KacLandau.Hierarchy.Exchange.Identify
end

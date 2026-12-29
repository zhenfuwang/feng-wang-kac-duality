import KacLandau.HierarchyPatchBest
import KacLandau.HierarchyOriginal

/-! # Full-sequence convergence via the projected energy estimate

The only additional condition on extracted fields is spatial approximation.
In particular this proof does not use concentration or an energy-class
representative of the limiting hierarchy.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality
variable {T γ B M : ℝ} {f : Curve} {a : ScalarField} {k : ℕ} {φ : Velocity → ℝ}

theorem projected_sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (p : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (approx : ∀ (v : Levels), Rows.Spatial f T v → (∀ n, Rows.Joint (v n)) →
      (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) →
      (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) →
      ∀ l : ∀ n, 0 < n → LocalLimit γ T f a v n,
        ∀ n, ∀ hn : 0 < n, ∃ D : System f T n, D.Approximates (l n hn)) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ n, 0 < n → ∀ g : ℝ → Config n → ℝ, MixedTest (times T) volume (lift f g) →
        Tendsto (fun N => ∫ t, Compactness.timePair f
          (Compactness.scaled f (physical k B W) n N) g t ∂times T) atTop (𝓝 0) := by
  obtain ⟨W,y,d⟩ := original_limit h info mom p k c bp bd
  refine ⟨W,y,fun n hn g i => ?_⟩
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,q⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,_,w,sp,r,vc,z,l⟩ := d ψ e
  have zero := vanish_of_approximation h info mom p sp vc l (approx v sp r vc z l) n hn
  have a0 : (∫ t, Compactness.timePair f (v n) g t ∂times T) = 0 := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := times T)]
    refine integral_congr_ae ?_
    filter_upwards [zero] with t et
    unfold Compactness.timePair
    rw [← integral_zero (Config n) ℝ (μ := law n (f t).prob)]
    refine integral_congr_ae ?_
    filter_upwards [et] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have a' := w n g i
  rw [a0] at a'
  obtain ⟨u,hu⟩ := (a'.eventually_mem hs).exists
  exact q (θ u) hu

end KacLandau.Hierarchy.Bridge
end

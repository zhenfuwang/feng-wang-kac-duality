import KacLandau.HierarchyProjectionGraph
import KacLandau.HierarchyRegularLimit

/-! # Projections of the actual hierarchy limits and two criteria for uniqueness -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

open Duality
variable {k : ℕ} {B : ℝ} {φ : Velocity → ℝ}

def System.SpatialConvergence (D : System f T n) (l : LocalLimit γ T f a v n) : Prop :=
  (∀ j, ∀ t ∈ Icc (D.δ j) T, ((D.frames l j).gram t).det ≠ 0) ∧
  (∀ᵐ t ∂times T, Tendsto (fun j => D.error l j t) atTop (𝓝 0)) ∧
  Tendsto (fun j => ∫ t in Ioc (D.δ j) T, D.error l j t) atTop (𝓝 0)

theorem projection_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ D : ∀ n, System f T n, (∀ n, Nonempty (Exhaustive (positive_reference h moment) (D n))) ∧
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧
        (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) ∧
        ∀ n, 0 < n → ∃ l : LocalLimit γ T f a v n, (D n).SpatialConvergence l := by

  choose D d using fun n => exhaustion (positive_reference h moment) z n
  obtain ⟨W,y,a⟩ := regular_limit h info moment z k c bp bd
  refine ⟨D,d,W,y,fun ρ mono => ?_⟩
  obtain ⟨θ,v,i,w,sp,r,vc,b,l⟩ := a ρ mono
  refine ⟨θ,v,i,w,sp,r,vc,b,fun n hn => ?_⟩
  have e := (d n).some
  have q := (l n hn).1
  exact ⟨q,e.nonsingular q,e.dense q sp (vc n).slices,e.integrated_error q sp (vc n)⟩

theorem energy_sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (p : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (energy : ∀ D : ∀ n, System f T n, (∀ n, Nonempty (Exhaustive (positive_reference h mom) (D n))) →
       ∀ (v : Levels), Rows.Spatial f T v → (∀ n, Rows.Joint (v n)) →
      (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) →
      (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) →
      ∀ l : ∀ n, 0 < n → LocalLimit γ T f a v n,
        (∀ n, ∀ hn : 0 < n, (D n).SpatialConvergence (l n hn)) →
        (∀ n, 0 < n → StripEquations γ T f a v n) ∨
        (∀ n, ∀ hn : 0 < n, Nonempty ((D n).AdjointBound (l n hn)))) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ n, 0 < n → ∀ g : ℝ → Config n → ℝ, MixedTest (times T) volume (lift f g) →
        Tendsto (fun N => ∫ t, Compactness.timePair f
          (Compactness.scaled f (physical k B W) n N) g t ∂times T) atTop (𝓝 0) := by
  obtain ⟨D,ex,W,y,d⟩ := projection_limit h info mom p k c bp bd
  refine ⟨W,y,fun n hn g i => ?_⟩
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,q⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,_,w,sp,r,vc,z,l⟩ := d ψ e
  choose a b using l
  have zero : ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
    rcases energy D ex v sp r vc z a b with eq|adj
    · exact strip_vanish h info mom p sp vc eq n hn
    exact vanish_of_adjoint h info mom p sp vc a
      (fun i hi => ⟨D i,ex i,adj i hi⟩) n hn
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

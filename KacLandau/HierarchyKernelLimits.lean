import KacLandau.HierarchyKernelSign

/-! # Energy projections along the subsequences of the finite hierarchy -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

open Duality
variable {k : ℕ} {B : ℝ} {φ : Velocity → ℝ}

theorem projected_energy_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ D : ∀ n, System f T n, (∀ n, Nonempty (Exhaustive (positive_reference h moment) (D n))) ∧
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧
        (∀ g : Factors 0, ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k)) ∧
        ∀ n, 0 < n → ∃ l : LocalLimit γ T f a v n, (D n).SpatialConvergence l ∧
          (∀ b c : ℝ, Tendsto (fun j => ∫ t in Ioc 0 T,
            |kernelPart γ f a b c ((D n).project l j) (v (n+2)) t -
             kernelPart γ f a b c (v n) (v (n+2)) t|) atTop (𝓝 0)) ∧
          (∀ᵐ t ∂volume.restrict (Ioc 0 T),
            Tendsto (fun j => ∫ s in Ioc t T, ((D n).frames l j).differential s) atTop
              (𝓝 (-levelEnergy f v n t / 2 - ∫ s in Ioc t T, interactions γ f a n (v n) v s))) := by
  obtain ⟨D,d,W,y,r⟩ := projection_limit h info moment z k c bp bd
  refine ⟨D,d,W,y,fun ρ mono => ?_⟩
  obtain ⟨θ,v,i,w,sp,u,cap,endpt,loc⟩ := r ρ mono
  refine ⟨θ,v,i,w,sp,u,cap,endpt,fun n hn => ?_⟩
  obtain ⟨l,g⟩ := loc n hn
  have e := (d n).some
  exact ⟨l,g,fun b c => (e.kernel_projection l h info moment sp u cap b c).1,
    e.differential_limit l h info moment sp u cap⟩

end KacLandau.Hierarchy.Bridge
end

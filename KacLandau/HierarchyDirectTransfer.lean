import KacLandau.HierarchyDirectSmoothSign

/-! # Strong convergence of the clipped energy and the local Dirichlet form -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}

variable {V : ℕ → Config (n+1) → ℝ} {G : ℕ → Index (n+1) → Config (n+1) → ℝ}

theorem thermal_limit (p : Spatial γ P.val) (k : ℕ) (m : Measurable φ)
    (a : ∀ j, Measurable (V j)) (t : ∀ᵐ x, Tendsto (fun j => V j x) atTop (𝓝 (φ x)))
    (d : ∀ i, Strong volume (fun j => G j i) (D i)) :
    Tendsto (fun j => thermal γ P k (V j) (G j)) atTop (𝓝 (thermal γ P k φ D)) := by
  have e (j i) := (sector_eq p k (a j) (fun i => (d i).lp j) i).2
  have r (i) := (sector_eq p k m (fun i => (d i).limit) i).2
  simp only [thermal,e,r]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun l _ => ?_
  obtain ⟨q,_,b⟩ := entry_bound p k i j l
  obtain ⟨_,c⟩ := (truncation k).bound₂
  have w := (d (i,j)).multiplier
    (v := fun a x => curve k (V a x)) (g := fun x => curve k (φ x))
    (fun j => ((truncation k).cont.measurable.comp (a j)).aestronglyMeasurable)
    ((truncation k).cont.measurable.comp m).aestronglyMeasurable
    (t.mono fun x h => ((truncation k).cont.tendsto _).comp h)
    (fun j x => c _) (fun x => c _)
  exact (w.multiplier (v := fun _ => entry γ P k i j l) (fun _ => q.aestronglyMeasurable)
    q.aestronglyMeasurable (ae_of_all _ fun _ => tendsto_const_nhds) (fun _ => b) b).pair (d (i,l))

theorem test_m (k : ℕ) (m : Measurable φ) : Measurable (test k φ) :=
  (cutoff_smooth k).continuous.measurable.mul ((slope_two k).continuous.measurable.comp m)

theorem test_fixed (P : PDF Velocity) (k : ℕ) (m : Measurable φ)
    (a : ∀ j, Measurable (V j)) (t : ∀ᵐ x, Tendsto (fun j => V j x) atTop (𝓝 (φ x))) :
    Strong (law (n+1) P.prob) (fun j => test k (V j)) (test k φ) := by
  obtain ⟨C,c⟩ := (truncation k).bound
  have z (ψ : Config (n+1) → ℝ) (x) : ‖test k ψ x‖ ≤ C := by
    rw [test,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cutoff k x from shellCut_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shellCut_le _ _)).trans (c _)
  rw [← PDF.prob_tensor]
  have l := Strong.const (memLp_const (μ := (P.tensor (n+1)).prob) (p := 2) (1:ℝ))
  have u : ∀ᵐ x ∂(P.tensor (n+1)).prob, Tendsto (fun j => V j x) atTop (𝓝 (φ x)) :=
    (withDensity_absolutelyContinuous _ _).ae_le t
  have r := l.multiplier (v := fun j => test k (V j)) (g := test k φ)
    (fun j => (test_m k (a j)).aestronglyMeasurable) (test_m k m).aestronglyMeasurable
    (u.mono fun x e => (((slope_two k).continuous.tendsto _).comp e).const_mul (cutoff k x))
    (fun _ => z _) (z _)
  simpa only [mul_one] using r

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

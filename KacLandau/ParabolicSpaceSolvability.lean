import KacLandau.ParabolicSpaceGaussian
import KacLandau.ParabolicSpaceRough

/-! # Appendix A. Classical solvability of the positive-viscosity equation

For arbitrary bounded smooth data we use the same reversible approximation
as for the integrated equation. The local elliptic bootstrap identifies
smooth spatial representatives of the powers of the generator. A local
Taylor expansion against compact tests then gives the trace of the spatial
gradient and of the right hand side even without global derivative bounds.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier Parabolic Parabolic.Interior

variable {n : ℕ} {P : PDF (Config n)} {γ ε M c A : ℝ} {χ : ℝ → ℝ}

/-- Every essentially bounded initial PDF, with no continuity or decay
assumption, has a solution smooth in space at every positive time. The
trace at time zero is strong in L². -/
theorem classical_viscous (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε)
    (cut : ViscousWalk.Profile χ) (rate : SmoothRate γ ε χ n)
    (m : 0 < M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (F : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      (F 0).prob = P.prob ∧ (∀ T > 0, IntegratedWeak (regularized γ ε χ n) T P F) ∧
      (∀ t x, F t x ≤ M) ∧ Strong M F V ∧ Trace P V ∧
      InteriorSolution (regularized γ ε χ n) F V ∧
      (∀ t > 0, ∀ T, ClassicalSolution γ ε χ T (fun s => (F (t+s)).val)) ∧
      (Exchangeable P.prob → ∀ t, Exchangeable (F t).prob) := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap m b
  have d := ViscousWalk.consistent_profile γ p cut n lo hi
  choose G l using ViscousWalk.exists_limit a (ViscousWalk.reversible_profile γ p cut n) d
  obtain ⟨F,V,f,u,h⟩ := polished_limit p rate (fun r => (cut.range r).1) d l
  have b' := fun t => (f t).cap
  exact ⟨F,V,(f 0).initial,fun _ q =>
    (integrated_iff q (fun φ w k => (d φ w k).int')).mpr (d.weak f),
    b',u,trace d.dense f u,h,fun _ ht => h.shift b' ht,
    fun hp t => (ViscousWalk.equivariant γ p cut n).limit hp (f t).dual⟩

/-- Smooth bounded initial data allow continuity of the solution, its first
spatial derivatives and its generator on the closed half-space. -/
theorem classical_bounded (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε)
    (cut : ViscousWalk.Profile χ) (rate : SmoothRate γ ε χ n)
    (dp : ContDiff ℝ ∞ P.val) (m : 0 < M) (b : ∀ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n), Enhanced γ ε χ (fun t => (F t).val) ∧ F 0 = P ∧
      (∀ t x, F t x ≤ M) ∧ (∀ T > 0, IntegratedWeak (regularized γ ε χ n) T P F) ∧
      (Exchangeable P.prob → ∀ t, Exchangeable (F t).prob) ∧
      ∀ (T : ℝ) (G : ℝ → Config n → ℝ), ClassicalSolution γ ε χ T G →
        G 0 = P.val → EqOn G (fun t => (F t).val) (Icc 0 T) := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := P) m (ae_of_all _ b)
  have d := ViscousWalk.consistent_profile γ p cut n lo hi
  choose G l using ViscousWalk.exists_limit a (ViscousWalk.reversible_profile γ p cut n) d
  have nn (r) := (cut.range r).1
  obtain ⟨F,h,e,f,_⟩ := pdf_of_limit p rate nn dp b d l
  refine ⟨F,h,e,fun t => (f t).cap,fun _ q =>
    (integrated_iff q (fun φ w k => (d φ w k).int')).mpr (d.weak f),
    fun hp t => (ViscousWalk.equivariant γ p cut n).limit hp (f t).dual,?_⟩
  intro T G g i
  exact g.unique (h.classical T) p.le nn (by rw [e,i])

/-- The classical regularization input to the initial-data approximation,
in every particle dimension and on every finite interval. -/
theorem classical_solvability (lo : -3 ≤ γ) (hi : γ ≤ 1) (T : ℝ) (n : ℕ) :
    ClassicalSolvability γ T n := by
  rintro ε p P dp ⟨c,A,cp,b⟩
  obtain ⟨F,_,e,_,_,_,_,_,h,_⟩ := enhanced_gaussian lo hi p
    (profile_truncation : ViscousWalk.Profile cutoffProfile)
    (smooth_rate γ p profile_smooth profile_zero) dp cp b
  exact ⟨fun t => (F t).val,h.classical T,congrArg PDF.val e,
    h.rhs.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)⟩

end KacLandau.Appendix
end

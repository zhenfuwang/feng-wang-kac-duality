import KacLandau.ParabolicPowers
import KacLandau.ParabolicInitial
import KacLandau.ParabolicFamily

/-!
# Appendix A. Existence with strong time regularity

The positive-viscosity laws have all powers of the generator in L² at each
positive time. For Gaussian data they also have pointwise Gaussian bounds.
These statements do not assert classical spatial regularity.

The time regularity argument also works for the singular master operator.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier Parabolic

variable {n : ℕ} {P : PDF (Config n)} {γ ε M c A : ℝ}

theorem strong_viscous (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε)
    (m : 0 < M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (F : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T P F) ∧
      (∀ t x, F t x ≤ M) ∧ Strong M F V ∧ Trace P V ∧
      Powers (regularized γ ε cutoffProfile n) V := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap m b
  have d := ViscousWalk.consistent γ p profile_truncation n lo hi
  choose F l using ViscousWalk.exists_limit a
    (ViscousWalk.reversible γ p profile_truncation n) d
  obtain ⟨V,u⟩ := strong d.dense l
  exact ⟨F,V,fun _ q => (integrated_iff q (fun φ v k => (d φ v k).int')).mpr (d.weak l),
    fun t => (l t).cap,u,trace d.dense l u,
    u.powers (regularized_core γ p profile_smooth profile_zero n) (fun _ => d.weak l)⟩

theorem strong_gaussian (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε)
    (cp : 0 < c) (b : ∀ x, c * Equilibrium.law.tensor n x ≤ P x ∧
      P x ≤ A * Equilibrium.law.tensor n x) :
    ∃ (F : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      F 0 = P ∧ (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T P F) ∧
      (∀ t ≥ 0, ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ F t x ∧
        F t x ≤ A * Heat.K (1 + 2*ε*t) x) ∧
      Strong (A * Heat.C n) F V ∧ Trace P V ∧ Powers (regularized γ ε cutoffProfile n) V := by
  have d := ViscousWalk.consistent γ p profile_truncation n lo hi
  obtain ⟨a,F,e,l,y⟩ := ViscousWalk.gaussian_limits p profile_truncation lo hi cp b
  obtain ⟨V,u⟩ := strong d.dense l
  refine ⟨F,V,e,fun _ q => (integrated_iff q (fun φ v k => (d φ v k).int')).mpr (d.weak l),
    ?_,u,trace d.dense l u,
    u.powers (regularized_core γ p profile_smooth profile_zero n) (fun _ => d.weak l)⟩
  exact fun t ht => by simpa only [ViscousWalk.spread,ViscousWalk.width,max_eq_left ht] using y t ht

theorem strong_master (lo : -3 ≤ γ) (hi : γ ≤ 1) (m : 0 < M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (F : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      (∀ T > 0, UniqueIntegrated (landauMaster γ n) T P F) ∧
      (∀ t x, F t x ≤ M) ∧ Strong M F V ∧ Trace P V := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap m b
  have r := collision_reversible γ n
  have d := collision_conservative γ n
  choose F l using a.exists_limit r (shells n) (fun j i => d _ (shell_radial n i) j)
  have k := master_consistent lo hi n
  obtain ⟨V,u⟩ := strong k.dense l
  exact ⟨F,V,fun _ q =>
    ((integrated_iff q (fun φ v z => (k φ v z).int')).mpr (k.weak l)).unique_master lo hi q,
    fun t => (l t).cap,u,trace k.dense l u⟩

end KacLandau.Appendix
end

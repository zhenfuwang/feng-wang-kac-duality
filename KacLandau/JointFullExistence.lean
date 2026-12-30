import KacLandau.JointFullEnhanced
import KacLandau.JointFullSoftSlope

/-! # Classical Fisher-decreasing approximations for every power-law exponent -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

open scoped ContDiff
variable {n : ℕ} {P : PDF (Config n)} {γ ε M c A : ℝ}

/-- The soft approximations are classical, uniformly bounded and exchangeable.
The cap only depends on the initial ceiling, even if the two Gaussian
constants vary throughout the approximation. -/
theorem soft_trajectory (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε) (e : ε ≤ 1)
    (dp : ContDiff ℝ ∞ P.val) (cp : 0 < c)
    (b : ∀ x, c * Equilibrium.law.tensor n x ≤ P x ∧ P x ≤ A * Equilibrium.law.tensor n x)
    (s : Exchangeable P.prob) (cap : ∀ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n), F 0 = P ∧
      (∀ T > 0, IntegratedWeak (regularized 0 ε (soft γ ε) n) T P F) ∧
      (∀ t ≥ 0, ∀ x, F t x ≤ M) ∧
      (∀ t ≥ 0, Exchangeable (F t).prob) ∧
      (∀ t ≥ 0, ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ F t x ∧ F t x ≤ A * Heat.K (1 + 2*ε*t) x) ∧
      (∀ T, Trajectory 0 ε (soft γ ε) T F) ∧
      AntitoneOn (fun t => (F t).jointFisher) (Ici 0) := by
  obtain ⟨F,_,i,w,y,_,_,_,h,r,q⟩ := Appendix.enhanced_gaussian (γ := 0)
    (by norm_num) (by norm_num) p (softProfile γ p e) (soft_smooth γ p) dp cp b
  have k := soft_frequency n lo hi p e
  have m : Integrable energy (F 0).prob := by rw [i]; exact initial_moment (fun x => (b x).2)
  have v : ∀ t ≥ 0, Exchangeable (F t).prob := fun t _ => q s t
  exact ⟨F,i,w,enhanced_cap h p (fun u => (soft_pos γ p u).le) (by rwa [i]),v,y,
    enhanced_trajectory h k p m r v,enhanced_antitone h k p m r v⟩

theorem soft_flow (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε) (e : ε ≤ 1)
    (dp : ContDiff ℝ ∞ P.val) (cp : 0 < c)
    (b : ∀ x, c * Equilibrium.law.tensor n x ≤ P x ∧ P x ≤ A * Equilibrium.law.tensor n x)
    (s : Exchangeable P.prob) (cap : ∀ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n),
      (∀ T > 0, IntegratedWeak (regularized 0 ε (soft γ ε) n) T P F) ∧
      (∀ t ≥ 0, ∀ x, F t x ≤ M) ∧
      AntitoneOn (fun t => (F t).jointFisher) (Ici 0) ∧ F 0 = P := by
  obtain ⟨F,i,w,v,_,_,_,j⟩ := soft_trajectory lo hi p e dp cp b s cap
  exact ⟨F,w,v,j,i⟩

end KacLandau.JointFisher.Angular.Full
end

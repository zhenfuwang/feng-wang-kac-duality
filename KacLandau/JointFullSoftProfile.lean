import KacLandau.JointFullSoft
import KacLandau.ParabolicWalk

/-! # Uniform bounds and smoothness of the collision frequency at fixed viscosity -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

open scoped ContDiff
variable {n : ℕ} {γ ε r : ℝ}

def baseRatio (ε t : ℝ) := (t + ε ^ 2) / (1 + ε ^ 2 * t)

def amplitude (γ ε : ℝ) (n : ℕ) (t : ℝ) := (baseRatio ε t) ^ (γ / 2) / n

theorem soft_eq (γ ε s : ℝ) :
    soft γ ε s = baseRatio ε (ε ^ 2 * s ^ 2) ^ (γ / 2) := by
  unfold soft baseRatio
  ring_nf

theorem soft_scaled (γ : ℝ) (p : 0 < ε) (s : ℝ) :
    soft γ ε (s / ε) = baseRatio ε (s ^ 2) ^ (γ / 2) := by
  rw [soft_eq,show ε^2 * (s/ε)^2 = s^2 by field_simp]

theorem soft_pos (γ : ℝ) (p : 0 < ε) (s : ℝ) : 0 < soft γ ε s := by
  unfold soft
  positivity

theorem base_pos (p : 0 < ε) (q : 0 ≤ r) : 0 < baseRatio ε r := by
  unfold baseRatio
  positivity

theorem base_bound (p : 0 < ε) (e : ε ≤ 1) (q : 0 ≤ r) :
    ε ^ 2 ≤ baseRatio ε r ∧ baseRatio ε r ≤ 1 / ε ^ 2 := by
  have z : ε ^ 2 * ε ^ 2 ≤ 1 := by
    rw [← pow_add]
    exact pow_le_one₀ p.le e
  unfold baseRatio
  rw [le_div_iff₀ (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right z q]
  · nlinarith

def softProfile (γ : ℝ) (p : 0 < ε) (e : ε ≤ 1) : ViscousWalk.Profile (soft γ ε) where
  height := max 1 (max ((ε^2) ^ (γ/2)) ((1/ε^2) ^ (γ/2)))
  ge := le_max_left _ _
  meas := by unfold soft; fun_prop
  range s := by
    refine ⟨(soft_pos γ p s).le,le_trans ?_ (le_max_right _ _)⟩
    rw [soft_eq]
    have h := base_bound p e (show 0 ≤ ε ^ 2 * s ^ 2 by positivity)
    rcases le_total (γ/2) 0 with a|a
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (by positivity) h.1 a)
    exact le_max_of_le_right (Real.rpow_le_rpow (by unfold baseRatio; positivity) h.2 a)

theorem soft_rate (γ : ℝ) (p : 0 < ε) (l : Label n) :
    Barrier.rate 0 ε (soft γ ε) l =
      amplitude γ ε n ∘ fun y => ‖L l.1 l.2.1 y‖ ^ 2 := by
  funext x
  simp [Barrier.rate,amplitude,soft_scaled γ p,L_apply,z,rel]

theorem soft_smooth (γ : ℝ) (p : 0 < ε) (l : Label n) :
    ContDiff ℝ ∞ (Barrier.rate 0 ε (soft γ ε) l) := by
  rw [soft_rate γ p l]
  have h := (L l.1 l.2.1).contDiff.norm_sq (ℝ) (n := ∞)
  have c : ContDiff ℝ ∞ (fun x => baseRatio ε (‖L l.1 l.2.1 x‖^2)) :=
    (h.add contDiff_const).div (contDiff_const.add (contDiff_const.mul h)) (fun x => by positivity)
  exact (c.rpow_const_of_ne (fun x => (base_pos p (sq_nonneg _)).ne')).div_const _

end KacLandau.JointFisher.Angular.Full
end

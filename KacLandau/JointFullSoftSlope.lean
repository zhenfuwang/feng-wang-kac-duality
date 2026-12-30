import KacLandau.JointFullSoftProfile

/-! # The logarithmic derivative bound, including both extreme exponents -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

variable {n : ℕ} {γ ε r : ℝ}

def exponent (γ ε r : ℝ) :=
  γ * (r / (r + ε ^ 2) - ε ^ 2 * r / (1 + ε ^ 2 * r))

theorem exponent_bound (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < ε) (e : ε ≤ 1) (q : 0 ≤ r) :
    -3 ≤ exponent γ ε r ∧ exponent γ ε r ≤ 1 := by
  have z : ε ^ 2 * ε ^ 2 ≤ 1 := by
    rw [← pow_add]
    exact pow_le_one₀ p.le e
  let d := r / (r + ε ^ 2) - ε ^ 2 * r / (1 + ε ^ 2 * r)
  have a : 0 ≤ d := by
    rw [show d = _ from rfl,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right z q]
  have b : d ≤ 1 := (sub_le_self _ (by positivity)).trans
    (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  change -3 ≤ γ * d ∧ γ * d ≤ 1
  constructor <;> nlinarith

theorem amplitude_derivative (γ : ℝ) (p : 0 < ε) (n : ℕ) (q : 0 < r) :
    HasDerivAt (amplitude γ ε n)
      (amplitude γ ε n r * (exponent γ ε r / (2*r))) r := by
  have h := (base_pos p q.le).ne'
  have a := hasDerivAt_id' r
  have d := (a.add_const (ε ^ 2)).div ((a.const_mul (ε ^ 2)).const_add 1) (by positivity)
  refine (((d.rpow_const (p := γ / 2) (Or.inl h)).div_const (n:ℝ))).congr_deriv ?_
  unfold amplitude exponent
  unfold baseRatio at h ⊢
  dsimp
  rw [Real.rpow_sub_one h]
  have b : r + ε^2 ≠ 0 := by positivity
  have c : 1 + ε^2*r ≠ 0 := by positivity
  field_simp

theorem soft_grad (γ : ℝ) (p : 0 < ε) (i j : Fin n) (x : Config n) (e : z i j x ≠ 0)
    (k : Fin n) (c : Axis) :
    grad (rateAt 0 ε (soft γ ε) i j) x k c =
      rateAt 0 ε (soft γ ε) i j x *
        (exponent γ ε (‖z i j x‖ ^ 2) * dz i j k * z i j x c / ‖z i j x‖ ^ 2) := by
  have q : 0 < ‖L i j x‖ ^ 2 := pow_pos (norm_pos_iff.mpr e) _
  have d := (amplitude_derivative γ p n q).comp_hasFDerivAt x ((L i j).hasFDerivAt.norm_sq)
  rw [grad,dir,rateAt,soft_rate γ p,d.fderiv]
  simp [L_unit]
  simp only [L_apply]
  ring

theorem soft_frequency (n : ℕ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < ε) (e : ε ≤ 1) : Frequency 0 ε (soft γ ε) n where
  smooth i j := (soft_smooth γ p (i,j,0,0)).of_le (by norm_cast)
  nn i j x := div_nonneg
    (mul_nonneg (soft_pos γ p _).le (Real.rpow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  slope i j x r := by
    obtain ⟨a,b⟩ := exponent_bound lo hi p e (sq_nonneg ‖z i j x‖)
    exact ⟨_,a,b,soft_grad γ p i j x r⟩

end KacLandau.JointFisher.Angular.Full
end

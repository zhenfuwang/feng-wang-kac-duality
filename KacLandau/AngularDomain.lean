import KacLandau.Consistency
import KacLandau.Majorant

/-!
# A sufficient criterion for the domain of the limiting generator

We use a radial power of one plus the total kinetic energy, which does not
change along any collision. The factors r and r² in the criterion come from
the angular acceleration and the quadratic part of the chain rule.
-/

noncomputable section
open Set MeasureTheory

namespace KacLandau

def order (n : ℕ) := 2*n+3

variable {n : ℕ} {γ : ℝ} (l : Label n) (x : Config n)

theorem relative_control (a : -3 ≤ γ) (b : γ ≤ 1) :
    ‖rel l x‖ ^ γ * (‖rel l x‖ + ‖rel l x‖ ^ 2) ≤
      16 * scale x ^ 3 * (1 + singular (rel l x)) := by
  by_cases h : ‖rel l x‖ = 0
  · rw [h]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (scale_pos _).le _))
      (add_nonneg zero_le_one (singular_nn _))
  rw [mul_add,← Real.rpow_add_one h,← Real.rpow_add_natCast h γ 2]
  have h₁ := power_scale l.1 l.2.1 (p := γ+1) (by linarith) (by linarith) x
  have h₂ := power_scale l.1 l.2.1 (p := γ+↑(2:ℕ)) (by push_cast; linarith)
    (by push_cast; linarith) x
  exact (add_le_add h₁ h₂).trans_eq (by unfold rel; ring)

theorem to_envelope (a : -3 ≤ γ) (b : γ ≤ 1) {r C : ℝ} (hc : 0 ≤ C)
    (h : |r| ≤ C / scale x ^ order n * (‖rel l x‖ + ‖rel l x‖ ^ 2)) :
    ‖rel l x‖ ^ γ * |r| ≤ (16 * C) * envelope l.1 l.2.1 x := by
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (relative_control l x a b)
    (div_nonneg hc (pow_nonneg (scale_pos x).le _))).trans ?_
  have h₁ := prod_decay_bound x
  have h₂ := add_nonneg zero_le_one (singular_nn (rel l x))
  have s := (scale_pos x).ne'
  unfold envelope
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ h₂) (by positivity : 0 ≤ 16*C))
  rw [order,pow_add]
  field_simp; rfl

def OrbitBound (l : Label n) (φ : Config n → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ p q, Twice (orbit l φ x) p q ∧ ∀ s,
    |q s| ≤ C / scale x ^ order n * (‖rel l x‖ + ‖rel l x‖ ^ 2)

theorem domain_of_orbits {φ : Config n → ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) (i : Integrable φ)
    (k : ∀ l, OrbitBound l φ) : Domain γ φ := by
  refine ⟨i,fun j => ?_⟩
  obtain ⟨C,c,h⟩ := k j
  refine ⟨_,(envelope_int j.1 j.2.1).const_mul (16*C),fun y => ?_⟩
  obtain ⟨p,q,d,e⟩ := h y
  exact ⟨p,q,d,fun s => to_envelope j y a b c (e s)⟩

end KacLandau
end

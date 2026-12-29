import KacLandau.SDEApprox
import KacLandau.AngularIntegral

/-! # Square integrability of the compact-test generator down to γ = -2 -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.SDE.Approx

variable {n : ℕ} {γ : ℝ} {φ : Config n → ℝ}

theorem angular_square (lo : -2 ≤ γ) (hi : γ ≤ 1) (l : Label n)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    MemLp (angularTerm γ l φ) 2 := by
  let δ := min 1 (2*γ+1)
  have j (a : ℝ) (p : -3 ≤ a) (q : a ≤ 1) :=
    (domain_of_orbits p q (d.continuous.integrable_of_hasCompactSupport k)
      (fun r => compact_orbit r φ d k)).angular_integrable d l
  have i := j γ (by linarith) hi
  have u := j δ (le_min (by norm_num) (by linarith)) (min_le_left _ _)
  obtain ⟨C,c,h⟩ := compact_orbit l φ d k
  rw [memLp_two_iff_integrable_sq i.1]
  refine ((u.abs.const_mul (2*C)).add (i.abs.const_mul (16*C))).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable i.1) (ae_of_all _ fun x => ?_)
  obtain ⟨p,q,t,b⟩ := h x
  have z := b 0
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  simp only [Pi.add_apply,angularTerm,angular,t.eq,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have r := norm_nonneg (rel l x)
  have s := scale_one x
  have v : 0 < scale x := scale_pos x
  rcases le_or_gt ‖rel l x‖ 1 with a|a
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have y : |q 0| ≤ 2*C*‖rel l x‖ :=
      z.trans ((mul_le_mul_of_nonneg_right (div_le_self c (one_le_pow₀ s)) (by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one r a (by decide : (2:ℕ) ≠ 0)) c]))
    rcases r.eq_or_lt with e|e
    · rw [← e,mul_zero] at y
      simp [le_antisymm y (abs_nonneg _)]
    calc
      _ = (‖rel l x‖ ^ (2*γ)) * |q 0| * |q 0| := by
        rw [two_mul,Real.rpow_add e]; ring
      _ ≤ (‖rel l x‖ ^ (2*γ)) * (2*C*‖rel l x‖) * |q 0| := by gcongr
      _ = 2*C * (‖rel l x‖ ^ (2*γ+1) * |q 0|) := by rw [Real.rpow_add_one e.ne']; ring
      _ ≤ _ := by
        have b := Real.rpow_le_rpow_of_exponent_ge e a (min_le_right (1:ℝ) (2*γ+1))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (abs_nonneg _)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have w : ‖rel l x‖ ≤ 2*scale x := relative_scale _ _ _
    have m : ‖rel l x‖ ^ γ ≤ ‖rel l x‖ :=
      (Real.rpow_le_rpow_of_exponent_le a.le hi).trans_eq (Real.rpow_one _)
    have g : scale x ^ 3 ≤ scale x ^ order n :=
      pow_le_pow_right₀ s (by unfold order; omega)
    refine (mul_le_mul m z (abs_nonneg _) r).trans ?_
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have y : ‖rel l x‖ + ‖rel l x‖ ^ 2 ≤ 8 * scale x ^ 2 := by
      nlinarith [pow_le_pow_left₀ r w 2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right w c) y (by positivity) (by positivity)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left g c])

theorem generator_square (lo : -2 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Integrable (fun x => (generator γ n φ x)^2) := by
  have e : generator γ n φ = master γ n φ :=
    (funext (generator_eq_master γ φ)).trans (master_eq γ d).symm
  have v : MemLp (master γ n φ) 2 := by
    unfold master
    simp only [div_eq_mul_inv]
    exact memLp_finsetSum _ (fun l _ => (angular_square lo hi l d k).mul_const _)
  rw [e]
  exact (memLp_two_iff_integrable_sq v.1).mp v

end KacLandau.SDE.Approx
end

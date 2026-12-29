import KacLandau.SDEContinuityFourth

/-!
# Near and far estimates including the Coulomb endpoint

Split the relative distance at δ². Inside this ball the inverse square
is bounded by δ times the integrable power -5/2. Outside the ball it is
bounded by δ⁻⁴. The spatial decay is retained in the first estimate.
-/

noncomputable section
open MeasureTheory Set Finset
namespace KacLandau.SDE.Approx

variable {n : ℕ} {γ : ℝ} {φ : Config n → ℝ}

def sharp (i j : Fin n) (x : Config n) :=
  (∏ k, decay (x k)) * localPow (-5/2) (x i - x j)

theorem sharp_int (i j : Fin n) : Integrable (sharp i j) := by
  have k : Integrable (fun x : Config n => localPow (-5/2) (x i - x j))
      (law n basePDF.prob) := by
    by_cases e : i = j
    · simp [e,localPow,Real.zero_rpow (by norm_num : (-5/2:ℝ) ≠ 0)]
    have c (x) : basePDF x ≤ 1/normZ :=
      div_le_div_of_nonneg_right (decay_le x) normZ_pos.le
    exact (mp_pair basePDF.prob e).integrable_comp_of_integrable
      (basePDF.relative_int c (localPow_int (by norm_num)))
  have h := (basePDF.tensor_int.mp k).const_mul (normZ^n)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [sharp,basePDF,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ normZ_pos.ne')]

theorem sharp_nn (i j : Fin n) (x : Config n) : 0 ≤ sharp i j x :=
  mul_nonneg (prod_nonneg fun _ _ => (decay_pos _).le) (localPow_nn _ _)

theorem sharp_near {r δ : ℝ} (p : 0 < r) (e : 0 < δ) (l : r ≤ δ^2) :
    r ^ (-2:ℝ) ≤ δ * r ^ (-5/2:ℝ) := by
  calc
    _ = √r * r ^ (-5/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add p]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨e.le,l⟩) (by positivity)

theorem sharp_far {r δ : ℝ} (p : 0 < r) (e : 0 < δ) (l : δ^2 ≤ r) :
    r ^ (-2:ℝ) ≤ 1/δ^4 := by
  rw [Real.rpow_neg p.le,Real.rpow_two,← one_div]
  exact one_div_le_one_div_of_le (by positivity : 0 < δ^4)
    (by simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg δ) l 2)

theorem angular_split (lo : -3 ≤ γ) (hi : γ ≤ 1) (l : Label n)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Config n) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      |angularTerm γ l φ x| ≤ C/δ^4 + δ*(C*sharp l.1 l.2.1 x) := by
  obtain ⟨C,c,h⟩ := compact_orbit l φ d k
  refine ⟨16*C,by positivity,fun x δ e a => ?_⟩
  obtain ⟨p,q,t,b⟩ := h x
  have z := b 0
  rw [angularTerm,angular,t.eq,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have r := norm_nonneg (rel l x)
  have s := scale_one x
  have v : 0 < scale x := scale_pos x
  have n0 := sharp_nn l.1 l.2.1 x
  rcases lt_or_ge ‖rel l x‖ 1 with g|g
  · rcases r.eq_or_lt with u|u
    · rw [← u] at z
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at z
      rw [le_antisymm z (abs_nonneg _),mul_zero]
      positivity
    have y : ‖rel l x‖ ^ γ * |q 0| ≤
        (2*C/scale x ^ order n) * ‖rel l x‖ ^ (-2:ℝ) := by
      calc
        _ ≤ ‖rel l x‖ ^ γ * (C/scale x ^ order n * (2*‖rel l x‖)) := by
          refine mul_le_mul_of_nonneg_left (z.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 2*C/scale x ^ order n * ‖rel l x‖ ^ (γ+1) := by rw [Real.rpow_add_one u.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge u g.le (by linarith)) (by positivity)
    refine y.trans ?_
    rcases le_total ‖rel l x‖ (δ^2) with j|j
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have h1 : (2*C / scale x ^ order n) ≤ 16*C * ∏ i, decay (x i) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (by linarith) ((one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ s (show 2*n ≤ order n by unfold order; omega))).trans
          (prod_decay_bound x)) (by positivity) (by positivity)
      refine (mul_le_mul h1 (sharp_near u e j) (by positivity)
        (mul_nonneg (by positivity) (prod_nonneg fun _ _ => (decay_pos _).le))).trans_eq ?_
      unfold rel at g
      rw [sharp,localPow,indicator_of_mem (mem_ball_zero_iff.mpr g)]
      unfold rel
      ring
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have h1 : 2*C / scale x ^ order n ≤ 16*C :=
        (div_le_self (by positivity) (one_le_pow₀ s)).trans (by linarith)
      exact (mul_le_mul h1 (sharp_far u e j) (by positivity) (by positivity)).trans_eq (by ring)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine le_trans ?_ (le_div_self (by positivity : 0 ≤ 16*C) (by positivity : 0 < δ^4) (pow_le_one₀ e.le a))
    have w : ‖rel l x‖ ≤ 2*scale x := relative_scale _ _ _
    have m : ‖rel l x‖ ^ γ ≤ ‖rel l x‖ :=
      (Real.rpow_le_rpow_of_exponent_le g hi).trans_eq (Real.rpow_one _)
    have o : scale x ^ 3 ≤ scale x ^ order n :=
      pow_le_pow_right₀ s (by unfold order; omega)
    refine (mul_le_mul m z (abs_nonneg _) r).trans ?_
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have y : ‖rel l x‖ + ‖rel l x‖ ^ 2 ≤ 8 * scale x ^ 2 := by
      nlinarith [pow_le_pow_left₀ r w 2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right w c) y (by positivity) (by positivity)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left o c])

end KacLandau.SDE.Approx
end

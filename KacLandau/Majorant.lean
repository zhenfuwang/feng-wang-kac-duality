import KacLandau.LocalPower
import KacLandau.System

/-! # An integrable majorant for each relative-velocity singularity -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

theorem PDF.relative_int (P : PDF Velocity) {M : ℝ} (c : ∀ x, P x ≤ M)
    {g : Velocity → ℝ} (h : Integrable g) :
    Integrable (fun z : Velocity × Velocity => g (z.1 - z.2)) (P.prob.prod P.prob) := by
  apply P.expect_pair_int.mpr
  have i : Integrable (fun z : Velocity × Velocity => g (z.1 - z.2) * P z.2) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (h.mul_prod P.int)
  have k := i.bdd_mul (P.meas.comp measurable_fst).aestronglyMeasurable (c := M)
    (ae_of_all _ fun z => (Real.norm_of_nonneg (P.nonneg z.1)).le.trans (c z.1))
  exact k.congr (ae_of_all _ fun z => by simp only [Function.comp_apply]; ring)

variable {n : ℕ} (i j : Fin n)

def envelope (i j : Fin n) (x : Config n) :=
  (∏ k, decay (x k)) * (1 + singular (x i - x j))

theorem envelope_int : Integrable (envelope i j) := by
  have k : Integrable (fun x : Config n => singular (x i - x j)) (law n basePDF.prob) := by
    by_cases e : i = j
    · simp [e,singular_zero]
    have c (x) : basePDF x ≤ 1/normZ :=
      div_le_div_of_nonneg_right (decay_le x) normZ_pos.le
    exact (mp_pair basePDF.prob e).integrable_comp_of_integrable
      (basePDF.relative_int c singular_int)
  have y : Integrable (fun x : Config n => 1 + singular (x i - x j)) (law n basePDF.prob) :=
    (integrable_const (1:ℝ)).add k
  have h := (basePDF.tensor_int.mp y).const_mul (normZ^n)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [envelope,basePDF,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ normZ_pos.ne')]

def scale {n : ℕ} (x : Config n) := 1 + energy x

theorem scale_one (x : Config n) : 1 ≤ scale x := le_add_of_nonneg_right (energy_nn _)

theorem scale_pos (x : Config n) : 0 < scale x := zero_lt_one.trans_le (scale_one _)

theorem size_le_scale (x : Config n) : size (x i) ≤ scale x := by
  unfold scale size
  exact add_le_add le_rfl (single_energy x i)

theorem prod_decay_bound (x : Config n) :
    1 / scale x ^ (2*n) ≤ ∏ k, decay (x k) := by
  have a (k : Fin n) : 1 / scale x ^ 2 ≤ decay (x k) :=
    div_le_div_of_nonneg_left one_pos.le (pow_pos (size_pos _) _)
      (pow_le_pow_left₀ (size_pos _).le (size_le_scale k x) _)
  have b := prod_le_prod (s := univ) (fun _ _ =>
    div_nonneg zero_le_one (sq_nonneg (scale x))) (fun k _ => a k)
  simpa only [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow,← pow_mul] using b

@[fun_prop] theorem scale_cont : Continuous (scale (n := n)) := continuous_const.add energy_cont

theorem relative_scale (x : Config n) : ‖x i - x j‖ ≤ 2 * scale x := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_le_size _).trans (size_le_scale i x))
      ((norm_le_size _).trans (size_le_scale j x)))

theorem power_scale {p : ℝ} (a : -2 ≤ p) (b : p ≤ 3) (x : Config n) :
    ‖x i - x j‖ ^ p ≤ 8 * scale x ^ 3 * (1 + singular (x i - x j)) := by
  have h := one_le_pow₀ (scale_one x) (n := 3)
  have t := singular_nn (x i - x j)
  rcases lt_or_ge ‖x i - x j‖ 1 with l|l
  · exact (power_near a l).trans
      (le_mul_of_one_le_left (by linarith) (by linarith))
  refine (Real.rpow_le_rpow_of_exponent_le l b).trans ?_
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine (pow_le_pow_left₀ (norm_nonneg _) (relative_scale i j x) 3).trans ?_
  rw [mul_pow,show (2:ℝ)^3 = 8 by norm_num]
  exact le_mul_of_one_le_right (by linarith) (by linarith)

end KacLandau
end

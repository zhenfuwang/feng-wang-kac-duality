import KacLandau.System
import KacLandau.LogTail

/-!
# Entropy on the noncompact configuration space

Integrable dual tests for x log x are obtained by localizing to an energy
shell. The exponential term is dominated by the limiting density plus an
integrable Gaussian, including on vacuum regions.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} (Q : PDF (Config n))

def entropyTest (k : ℕ) := ((shells n).sets k).indicator
  (fun x => log (max (Q x) (exp (-(k : ℝ) - energy x))) + energy x)

theorem entropyTest_meas (k : ℕ) : Measurable (entropyTest Q k) :=
  (((Q.meas.max ((measurable_const.sub energy_cont.measurable).exp)).log).add
    energy_cont.measurable).indicator ((shells n).meas k)

theorem entropyTest_int {M : ℝ} (hm : 1 ≤ M) (b : ∀ x, Q x ≤ M) (k : ℕ) :
    Integrable (entropyTest Q k) := by
  apply (integrable_indicator_iff ((shells n).meas k)).mpr
  have j : Measurable (fun x => log (max (Q x) (exp (-(k : ℝ) - energy x))) + energy x) :=
    ((Q.meas.max ((measurable_const.sub energy_cont.measurable).exp)).log).add energy_cont.measurable
  refine IntegrableOn.of_bound ((shells n).finite k) j.aestronglyMeasurable (log M + k) ?_
  filter_upwards [ae_restrict_mem ((shells n).meas k)] with x hx
  have a := log_le_log (exp_pos (-(k : ℝ) - energy x))
    (le_max_right (Q x) _)
  rw [log_exp] at a
  have v : exp (-(k : ℝ) - energy x) ≤ M :=
    (exp_le_one_iff.mpr (by linarith [energy_nn x, Nat.cast_nonneg (α := ℝ) k])).trans hm
  have p := log_le_log (lt_max_of_lt_right (exp_pos _)) (max_le (b x) v)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [log_nonneg hm,show energy x ≤ k from hx]

theorem penalty_bound (k : ℕ) (x : Config n) :
    exp (entropyTest Q k x - energy x) ≤ Q x + exp (-energy x) := by
  unfold entropyTest
  by_cases e : x ∈ (shells n).sets k
  · rw [indicator_of_mem e,add_sub_cancel_right,exp_log (lt_max_of_lt_right (exp_pos _))]
    exact max_le (le_add_of_nonneg_right (exp_pos _).le)
      ((exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
        (le_add_of_nonneg_left (Q.nonneg x)))
  rw [indicator_of_notMem e,zero_sub]
  exact le_add_of_nonneg_left (Q.nonneg x)

theorem shell_eventually (x : Config n) : ∀ᶠ k in atTop, x ∈ (shells n).sets k := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (shells n).sets i by rw [(shells n).cover]; trivial)
  exact (eventually_ge_atTop k).mono fun m hm => (shells n).mono hm hk

theorem entropy_floor (x : Config n) :
    Tendsto (fun k : ℕ => exp (-(k : ℝ) - energy x)) atTop (𝓝 0) :=
  by
    simp only [sub_eq_add_neg,exp_add]
    simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const
        (exp (-energy x))

theorem penalty_limit (z : Integrable (fun x : Config n => exp (-energy x))) :
    Tendsto (fun k => ∫ x, exp (entropyTest Q k x - energy x)) atTop (𝓝 1) := by
  rw [← Q.mass]
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((entropyTest_meas Q k).sub energy_cont.measurable).exp.aestronglyMeasurable)
    (Q.int.add z) (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (exp_pos _).le]
    exact penalty_bound Q k x
  have u := (tendsto_const_nhds (x := Q x)).max (entropy_floor x)
  rw [max_eq_left (Q.nonneg x)] at u
  refine u.congr' ?_
  filter_upwards [shell_eventually x] with k hk
  rw [entropyTest,indicator_of_mem hk,add_sub_cancel_right,exp_log (lt_max_of_lt_right (exp_pos _))]

theorem entropyTest_limit (a : Integrable (fun x => log (Q x)) Q.prob)
    (b : Integrable energy Q.prob) :
    Tendsto (fun k => ∫ x, entropyTest Q k x ∂Q.prob) atTop
      (𝓝 (Q.entropy + ∫ x, energy x ∂Q.prob)) := by
  rw [PDF.entropy_eq,← integral_add a b]
  refine tendsto_integral_of_dominated_convergence _
    (fun k => (entropyTest_meas Q k).aestronglyMeasurable) (a.add b).abs
      (fun k => ?_) ?_
  · filter_upwards [Q.prob_pos] with x hx
    rw [Real.norm_eq_abs,entropyTest]
    by_cases w : x ∈ (shells n).sets k
    · rw [indicator_of_mem w]
      by_cases y : exp (-(k : ℝ) - energy x) ≤ Q x
      · rw [max_eq_left y]; exact le_rfl
      have u := log_le_log hx (not_le.mp y).le
      rw [max_eq_right (not_le.mp y).le,log_exp]
      rw [log_exp] at u
      simp only [Pi.add_apply]
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        -(k : ℝ) - energy x + energy x ≤ 0)]
      exact le_trans (by linarith : _ ≤ -(log (Q x) + energy x)) (neg_le_abs _)
    rw [indicator_of_notMem w,abs_zero]
    exact abs_nonneg _
  filter_upwards [Q.prob_pos] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [shell_eventually x,(entropy_floor x).eventually (gt_mem_nhds hx)]
    with k hk h
  rw [entropyTest,indicator_of_mem hk,max_eq_left h.le]

theorem tangent_entropy {p v : ℝ} (hp : 0 ≤ p) :
    p * v + p - exp v ≤ p * log p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h,(exp_pos v).le]
  have a := log_le_sub_one_of_pos (div_pos (exp_pos v) h)
  rw [log_div (exp_pos v).ne' h.ne', log_exp] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at b
  linarith

end KacLandau.Barrier
end

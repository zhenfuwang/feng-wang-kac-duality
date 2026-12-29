import KacLandau.WienerExtension

/-! # Fourth moment of a Gaussian increment and summable tail estimates -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace KacLandau.Wiener

def fourth := ∫ x : ℝ, ‖x‖ ^ 4 ∂gaussianReal 0 1

theorem fourth_int (w : ℝ≥0) : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 w) := by
  have j := memLp_id_gaussianReal' (μ := 0) (v := w) (↑(4:ℕ)) (by simp)
  exact j.integrable_norm_pow (p := 4) (by decide)

theorem fourth_eq (v : ℝ≥0) :
    (∫ x : ℝ, ‖x‖^4 ∂gaussianReal 0 v) = (v:ℝ)^2 * fourth := by
  have e : NNReal.mk ((Real.sqrt (v:ℝ))^2) (sq_nonneg _) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have r : HasLaw (fun x : ℝ => Real.sqrt (v:ℝ) * x) (gaussianReal 0 v) (gaussianReal 0 1) :=
    ⟨by fun_prop,by rw [gaussianReal_map_const_mul,mul_zero,e,mul_one]⟩
  rw [← r.integral_comp (fourth_int v).1]
  have q : (Real.sqrt (v:ℝ))^4 = (v:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt v.coe_nonneg]
  simp only [Function.comp_def,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,q,integral_const_mul,fourth]

theorem increment_aux {U : Path → ℝ} {v : ℝ≥0} (h : HasLaw U (gaussianReal 0 v) law) :
    Integrable (fun x => ‖U x‖^4) law ∧
    (∫ x, ‖U x‖^4 ∂law) = (v:ℝ)^2 * fourth := by
  have i := fourth_int v
  have j := h.integral_comp (f := fun x : ℝ => ‖x‖^4) i.1
  have k := h.integrable_comp (f := fun x : ℝ => ‖x‖^4) i
  simp only [Function.comp_def] at j k
  exact ⟨k,j.trans (fourth_eq v)⟩

theorem increment (s t : ℝ≥0) :
    Integrable (fun x : Path => ‖x s - x t‖^4) law ∧
    (∫ x : Path, ‖x s - x t‖^4 ∂law) = dist (s:ℝ) (t:ℝ) ^ 2 * fourth := by
  simpa only [Pi.sub_apply,coordinate,coe_nndist] using! increment_aux (pre_brownian.hasLaw_sub s t)

theorem eventually_small {f : ℕ → Path → ℝ} {C : ℝ}
    (p : ∀ n x, 0 ≤ f n x) (i : ∀ n, Integrable (f n) law)
    (b : ∀ n, (∫ x, f n x ∂law) ≤ C * (1/32:ℝ)^n) :
    ∀ᵐ x ∂law, ∀ᶠ n in atTop, f n x < ((1/2:ℝ)^n)^4 := by
  let S (n : ℕ) := {x | ((1/2:ℝ)^n)^4 ≤ f n x}
  have a (n) : law.real (S n) ≤ C * (1/2:ℝ)^n := by
    apply le_of_mul_le_mul_left _ (show 0 < ((1/2:ℝ)^n)^4 by positivity)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (p n)) (i n) _).trans
      ((b n).trans_eq ?_)
    rw [← pow_mul,mul_comm n 4,pow_mul,mul_left_comm,← mul_pow]
    norm_num
  have j := Summable.of_nonneg_of_le (fun n => measureReal_nonneg (μ := law) (s := S n)) a
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left C)
  have k : (∑' n, law (S n)) ≠ ∞ := by
    have y := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := law) (s := S n)) j
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at y
    rw [← y]
    exact ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem k).mono fun _ hx => hx.mono fun _ h => not_le.mp h

end KacLandau.Wiener
end

import KacLandau.BackwardVariance
import KacLandau.TerminalVariance

/-!
# A direct dual proof of Theorem 1.1

Propagate the squared deviation of the terminal U-statistic. The scalar
duality identity at time zero then compares expectations of the signed test
under the true marginal and the tensor law. This proof uses no marginal
convergence, Wasserstein convergence or entropy convergence as an input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
namespace Duality

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

theorem mean_limit (P : ∀ n, Measure (Config n)) [∀ n, IsProbabilityMeasure (P n)]
    (w : ∀ n, Test (Config n)) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (d : Tendsto (fun n => ∫ x, (w n x - c)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w n x ∂P n) atTop (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  have l := d.sqrt
  rw [Real.sqrt_zero] at l
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) l
  have i := ((w n).integrable (P n)).sub' (integrable_const c)
  have e := abs_integral_le_integral_abs.trans
    (integral_abs_le_sqrt i ((sqTest (w n) c hc).integrable _))
  simpa only [Function.comp_apply, integral_sub ((w n).integrable _) (integrable_const _), integral_const,
    probReal_univ, one_smul] using e

theorem expect_difference (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    {k : ℕ} (hk : 0 < k) {φ : Velocity → ℝ} (d : Continuous φ)
    {B : ℝ} (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    Tendsto (fun n => (∫ x, observable k d bp b n x ∂(F n T).prob) -
      ∫ x, observable k d bp b n x ∂law n (f T).prob) atTop (𝓝 0) := by
  let u := localTest k d bp b
  let c := ∫ y, u y ∂law k (f T).prob
  have hc : c ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg u.nonneg, ?_⟩
    simpa [c] using integral_mono (u.integrable (law k (f T).prob)) (integrable_const (1:ℝ)) u.le_one
  let w := observable k d bp b
  let z (n) := sqTest (w n) c hc
  have q := variance_limit (f T).prob hk d bp b
  obtain ⟨i,r⟩ := control h info moment p
  have s (n) := trace h sys info moment p (z n)
  have y := along_start (τ := fun _ => 0) (fun _ => left_mem_Icc.mpr p.le) i r s q
  have u₀ := mean_limit (fun n => (F n T).prob) w hc (y.congr fun n => (s n).initial)
  have u₁ := mean_limit (fun n => law n (f T).prob) w hc q
  simpa only [sub_self] using u₀.sub u₁

end Duality
open Duality

/-- Theorem 1.1 at any positive final time, directly from the duality
argument with the terminal U-statistic. -/
theorem Article.theorem_1_1_duality {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    WeakChaos (fun n => F n T) (f T) := by
  intro k hk φ d c
  obtain ⟨A,j⟩ := c.exists_bound_of_continuous d.continuous
  let B := max 1 A
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have b (v) : |φ v| ≤ B := (Real.norm_eq_abs _).symm.le.trans ((j v).trans (le_max_right _ _))
  let g := fun y : Config k => ∏ i, φ (y i)
  have gm : Measurable g := Finset.measurable_fun_prod _ fun i _ =>
    d.continuous.measurable.comp (measurable_pi_apply i)
  have gi (P : PDF (Config k)) : Integrable (fun x => P x * g x) := by
    apply P.expect_int.mp
    refine (integrable_const (B^k)).mono' gm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    unfold g
    rw [Real.norm_eq_abs, Finset.abs_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (φ (y i)))
      (fun i _ => b (y i))
  have l := (expect_difference h sys info moment p hk d.continuous bp b).const_mul (2 * B^k)
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have u := (Article.finite_system h sys p (right_mem_Icc.mpr p.le) n).2.1
  have i := terminal_expect (μ := (F n T).prob) hn
    (fun e => (F n T).block (f T) u e.injective) d.continuous b
  have r := terminal_expect (μ := law n (f T).prob) (ν := law k (f T).prob) hn
    (fun e => mp_block (f T).prob e.injective) d.continuous b
  simp only [observable, dite_eq_left hn, test_expect, i, r, mul_sub,
    mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0), add_sub_add_right_eq_sub]
  rw [← PDF.prob_tensor, PDF.expect, PDF.expect, ← integral_sub (gi _) (gi _)]
  exact integral_congr_ae (ae_of_all _ fun _ => (sub_mul _ _ _).symm)

end KacLandau
end

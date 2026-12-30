import KacLandau.JointFisherBasic
import KacLandau.ParabolicKernel

/-! # Spatial dilations of joint laws and Fisher information -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.HardScale

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X] [(volume : Measure X).IsAddHaarMeasure]
    {c M : ℝ} {n : ℕ}

/-- The density of the image of a law under multiplication by `c`. -/
def dilate (p : 0 < c) (P : PDF X) : PDF X where
  val x := (c ^ Module.finrank ℝ X)⁻¹ * P (c⁻¹ • x)
  meas := measurable_const.mul (P.meas.comp (measurable_const.smul measurable_id))
  nonneg x := mul_nonneg (by positivity) (P.nonneg _)
  int := (P.int.comp_smul (inv_ne_zero p.ne')).const_mul _
  mass := by
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume P.val p.le,
      P.mass,smul_eq_mul,mul_one,inv_mul_cancel₀ (pow_ne_zero _ p.ne')]

theorem dilate_apply (p : 0 < c) (P : PDF X) (x : X) :
    dilate p P x = (c ^ Module.finrank ℝ X)⁻¹ * P (c⁻¹ • x) := rfl

theorem dilate_smooth (p : 0 < c) {P : PDF X} (d : ContDiff ℝ ∞ P.val) :
    ContDiff ℝ ∞ (dilate p P).val :=
  contDiff_const.mul (d.comp (contDiff_const.smul contDiff_id))

theorem dilate_cap (p : 0 < c) {P : PDF X} (b : ∀ x, P x ≤ M) (x : X) :
    dilate p P x ≤ (c ^ Module.finrank ℝ X)⁻¹ * M :=
  mul_le_mul_of_nonneg_left (b _) (by positivity)

private theorem pdf_ext {X : Type*} [MeasureSpace X] {P Q : PDF X} (h : ∀ x, P x = Q x) : P = Q := by
  cases P
  cases Q
  exact (PDF.mk.injEq ..).mpr (funext h)

theorem dilate_inv (p : 0 < c) (P : PDF X) :
    dilate (inv_pos.mpr p) (dilate p P) = P := by
  apply pdf_ext
  intro x
  rw [dilate_apply,dilate_apply,inv_inv,inv_smul_smul₀ p.ne',inv_pow,inv_inv,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ p.ne'),one_mul]

theorem dilate_tensor (p : 0 < c) (P : PDF Velocity) (n : ℕ) :
    dilate p (P.tensor n) = (dilate p P).tensor n := by
  apply pdf_ext
  intro x
  simp only [dilate_apply, PDF.tensor_apply, Pi.smul_apply, Finset.prod_mul_distrib,
    Module.finrank_pi_fintype, Finset.prod_const, Finset.sum_const, smul_eq_mul,
    inv_pow, ← pow_mul]
  ring_nf

theorem dilate_expect (p : 0 < c) (P : PDF X) (φ : X → ℝ) :
    ∫ x, φ x ∂(dilate p P).prob = ∫ x, φ (c • x) ∂P.prob := by
  rw [PDF.expect,PDF.expect]
  have e (x : X) : dilate p P x * φ x = (c ^ Module.finrank ℝ X)⁻¹ *
      (P (c⁻¹ • x) * φ (c • (c⁻¹ • x))) := by
    rw [smul_inv_smul₀ p.ne',dilate_apply,mul_assoc]
  simp_rw [e]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => P x * φ (c • x)) p.le,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ p.ne'),one_mul]

theorem dilate_prob (p : 0 < c) (P : PDF X) :
    (dilate p P).prob = P.prob.map (fun x => c • x) := by
  apply Measure.ext
  intro s hs
  have h := dilate_expect p P (s.indicator fun _ => (1:ℝ))
  have m : Measurable (fun x : X => c • x) := by fun_prop
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  have e : (fun x => s.indicator (fun _ => (1:ℝ)) (c • x)) =
      ((fun x => c • x) ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases hx : c • x ∈ s
    · rw [indicator_of_mem hx,indicator_of_mem]
      exact hx
    rw [indicator_of_notMem hx,indicator_of_notMem]
    exact hx
  rw [e,integral_indicator (m hs),setIntegral_const,smul_eq_mul,mul_one] at h
  rw [Measure.map_apply m hs]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

open JointFisher

/-- Pullback of test vector fields with the factor dictated by the gradient. -/
def pull (p : 0 < c) (v : Field n) : Field n where
  val x := c • v.val (c • x)
  smooth := (v.smooth.comp (contDiff_id.const_smul c)).const_smul c
  support := (v.support.comp_homeomorph (Homeomorph.smul (Units.mk0 c p.ne'))).comp_left
    (g := fun x => c • x) (smul_zero c)

theorem pull_fderiv (p : 0 < c) (v : Field n) (x : Config n) :
    fderiv ℝ (pull p v).val x = (c^2) • fderiv ℝ v.val (c • x) := by
  have d := (((v.smooth.differentiable one_ne_zero (c • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c))).const_smul c
  refine d.fderiv.trans ?_
  ext w
  simp [sq,mul_smul]

theorem pull_integrand (p : 0 < c) (v : Field n) (x : Config n) :
    integrand (pull p v) x = c ^ 2 * integrand v (c • x) := by
  simp only [integrand, JointFisher.div, pull_fderiv, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]
  rw [show (pull p v).val x = c • v.val (c • x) from rfl]
  rw [Barrier.Heat.energy_smul]
  ring

theorem dilate_fisher_le (p : 0 < c) (P : PDF (Config n)) :
    (dilate p P).jointFisher ≤ ENNReal.ofReal (c⁻¹ ^ 2) * P.jointFisher := by
  rw [PDF.jointFisher,PDF.jointFisher,ENNReal.mul_iSup]
  refine iSup_le fun v => le_iSup_of_le (pull p v) ?_
  simp only [dilate_expect,pull_integrand,integral_const_mul,
    ← ENNReal.ofReal_mul (sq_nonneg c⁻¹),← mul_assoc,← mul_pow,inv_mul_cancel₀ p.ne',
    one_pow,one_mul,le_refl]

theorem dilate_fisher (p : 0 < c) (P : PDF (Config n)) :
    (dilate p P).jointFisher = ENNReal.ofReal (c⁻¹ ^ 2) * P.jointFisher := by
  refine le_antisymm (dilate_fisher_le p P) ?_
  have h := dilate_fisher_le (inv_pos.mpr p) (dilate p P)
  rw [dilate_inv,inv_inv] at h
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg c⁻¹),← mul_pow,
    inv_mul_cancel₀ p.ne',one_pow,ENNReal.ofReal_one,one_mul]

end KacLandau.HardScale
end

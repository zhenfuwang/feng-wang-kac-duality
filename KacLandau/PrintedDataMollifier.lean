import KacLandau.HardScaleGaussian
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # The fixed unit-mass mollifier and its dilates in Appendix A -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace KacLandau.Appendix.Printed

variable {ε M : ℝ}

private def unitBump (v : Velocity) := Real.smoothTransition (1 - ‖v‖^2)

private theorem unitBump_smooth : ContDiff ℝ ∞ unitBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

private theorem unitBump_support : Function.support unitBump = Metric.ball 0 1 := by
  ext v
  rw [Function.mem_support,unitBump, Ne, Real.smoothTransition.zero_iff_nonpos,
    not_le,mem_ball_zero_iff]
  constructor
  · intro h
    nlinarith
  intro h
  nlinarith [norm_nonneg v]

private theorem unitBump_compact : HasCompactSupport unitBump := by
  rw [HasCompactSupport,tsupport,unitBump_support,closure_ball _ one_ne_zero]
  exact isCompact_closedBall _ _

private theorem unitBump_int : Integrable unitBump :=
  unitBump_smooth.continuous.integrable_of_hasCompactSupport unitBump_compact

private theorem unitBump_mass : 0 < ∫ v, unitBump v := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => Real.smoothTransition.nonneg _)
    unitBump_int).mpr ?_
  change 0 < volume (Function.support unitBump)
  rw [unitBump_support]
  exact Metric.measure_ball_pos _ _ one_pos

/-- A single radial mollifier, independent of ε and of the initial law. -/
def eta : PDF Velocity where
  val v := unitBump v / ∫ w, unitBump w
  meas := unitBump_smooth.continuous.measurable.div_const _
  nonneg _ := div_nonneg (Real.smoothTransition.nonneg _) unitBump_mass.le
  int := unitBump_int.div_const _
  mass := by rw [integral_div,div_self unitBump_mass.ne']

theorem eta_smooth : ContDiff ℝ ∞ eta.val := unitBump_smooth.div_const _

theorem eta_support : Function.support eta.val = Metric.ball 0 1 := by
  change Function.support (fun v => unitBump v / ∫ w, unitBump w) = _
  rw [Function.support_div,unitBump_support,Function.support_const unitBump_mass.ne',inter_univ]

theorem eta_compact : HasCompactSupport eta.val := by
  rw [HasCompactSupport,tsupport,eta_support,closure_ball _ one_ne_zero]
  exact isCompact_closedBall _ _

theorem eta_radial {x y : Velocity} (e : ‖x‖ = ‖y‖) : eta x = eta y := by
  simp only [eta,unitBump,e]

theorem eta_scale (p : 0 < ε) (v : Velocity) :
    HardScale.dilate p eta v = (ε^3)⁻¹ * eta (ε⁻¹ • v) := by
  rw [HardScale.dilate_apply]
  simp [Velocity,Axis]

theorem eta_scale_support (p : 0 < ε) :
    Function.support (HardScale.dilate p eta).val = Metric.ball 0 ε := by
  ext v
  rw [Function.mem_support,eta_scale,mul_ne_zero_iff, and_iff_right
    (inv_ne_zero (pow_ne_zero 3 p.ne')),← Function.mem_support,eta_support,
    mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_lt_iff₀ p,mul_one]

/-- The mollification in the displayed initial condition. The input law
is fixed. It need not have a bounded or a continuous density. -/
def mollify (P : PDF Velocity) (p : 0 < ε) : PDF Velocity where
  val := P.val ⋆[mul ℝ ℝ] (HardScale.dilate p eta).val
  meas := ((HardScale.dilate_compact p eta_compact).continuous_convolution_right
    (mul ℝ ℝ) P.int.locallyIntegrable (HardScale.dilate_smooth p eta_smooth).continuous).measurable
  nonneg x := integral_nonneg fun v => mul_nonneg (P.nonneg v) ((HardScale.dilate p eta).nonneg _)
  int := P.int.integrable_convolution (mul ℝ ℝ) (HardScale.dilate p eta).int
  mass := by
    rw [integral_convolution _ P.int (HardScale.dilate p eta).int,P.mass,PDF.mass]
    exact one_mul _

theorem mollify_apply (P : PDF Velocity) (p : 0 < ε) (v : Velocity) :
    mollify P p v = ∫ w, P w * HardScale.dilate p eta (v-w) := rfl

theorem mollify_smooth (P : PDF Velocity) (p : 0 < ε) : ContDiff ℝ ∞ (mollify P p).val :=
  (HardScale.dilate_compact p eta_compact).contDiff_convolution_right
    (mul ℝ ℝ) P.int.locallyIntegrable (HardScale.dilate_smooth p eta_smooth)

theorem mollify_cap {P : PDF Velocity} (p : 0 < ε) (b : ∀ v, P v ≤ M) (v : Velocity) :
    mollify P p v ≤ M := by
  let Q := HardScale.dilate p eta
  have j : Integrable (fun w => Q (v-w)) :=
    ((HardScale.dilate_smooth p eta_smooth).continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        ((HardScale.dilate_compact p eta_compact).comp_homeomorph (Homeomorph.subLeft v))
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (P.nonneg w) (Q.nonneg (v-w))) (j.const_mul M)
    (ae_of_all _ fun w => mul_le_mul_of_nonneg_right (b w) (Q.nonneg _))).trans ?_
  rw [integral_const_mul,integral_sub_left_eq_self,Q.mass,mul_one]

theorem mollify_bounded (P : PDF Velocity) (p : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ v, mollify P p v ≤ M := by
  obtain ⟨B,b⟩ := (HardScale.dilate_compact p eta_compact).exists_bound_of_continuous
    (HardScale.dilate_smooth p eta_smooth).continuous
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun v => ?_⟩
  rw [mollify_apply]
  refine le_trans ?_ (le_max_right _ _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (P.nonneg w) ((HardScale.dilate p eta).nonneg (v-w))) (P.int.mul_const B)
    (ae_of_all _ fun w => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (b _)) (P.nonneg w))).trans ?_
  rw [integral_mul_const,P.mass,one_mul]

end KacLandau.Appendix.Printed
end

import KacLandau.HardInitialDilation
import KacLandau.HardRamp

/-! # The derivative of the inner ramp along dilations -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

open Appendix

private def raySlope (h r t : ℝ) :=
  deriv cutoffProfile ((t^2*r-1)/h+3) * (2*t*r/h)

private theorem slope_cont (h r : ℝ) : Continuous (raySlope h r) := by
  unfold raySlope
  have := profile_deriv_smooth.continuous
  fun_prop

private theorem slope_integral {a b r h : ℝ} (q : a ≤ b) (p : 0 < h)
    (j : a^2*r ≤ 1 - 2*h) (l : 1 ≤ b^2*r) :
    (∫ t in Icc a b, raySlope h r t) = 1 := by
  let K (t : ℝ) := (t^2*r-1)/h + 3
  have d (t : ℝ) : HasDerivAt K (2*t*r/h) t := by
    have k := (((((hasDerivAt_id' t).pow 2).mul_const r).sub_const 1).div_const h).add_const 3
    simpa only [K,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using k
  have e (t : ℝ) : HasDerivAt (cutoffProfile ∘ K) (raySlope h r t) t :=
    (profile_smooth.differentiable (by simp) (K t)).hasDerivAt.comp t (d t)
  have ia : K a ≤ 1 := by
    have y := (div_le_iff₀ p).mpr (show a^2*r-1 ≤ (-2)*h by linarith)
    unfold K
    linarith
  have ib : 2 ≤ K b := by
    have y := div_nonneg (sub_nonneg.mpr l) p.le
    unfold K
    linarith
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le q,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
      ((slope_cont h r).intervalIntegrable a b),Function.comp_apply,Function.comp_apply,
    profile_zero _ ia,profile_truncation.far _ ib,sub_zero]

private theorem inner_dilate (h t : ℝ) (x : Config 2) :
    innerRamp h (s (t • x)) = t * raySlope h (s x) t := by
  have e : z (t • x) = t • z x := by simp [z,smul_sub]
  have r : s (t • x) = t^2 * s x := by
    rw [s,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,s]
  rw [r,innerRamp,raySlope]
  ring

/-- A ray crossing the entire inner strip sees a unit increment in the ramp.
The positive lower bound does not deteriorate as the strip shrinks. -/
theorem ray_lower {a b m h : ℝ} (p : 0 < a) (q : a < b) (u : 0 < m) (v : 0 < h)
    {W : Config 2 → ℝ} (d : Continuous W) {x : Config 2}
    (j : a^2*s x ≤ 1 - 2*h) (l : 1 ≤ b^2*s x)
    (w : ∀ t ∈ Icc a b, m ≤ W (t • x)) :
    m * a ≤ ∫ t in Icc a b, W (t • x) * innerRamp h (s (t • x)) := by
  simp_rw [inner_dilate]
  have i := slope_cont h (s x)
  have c : Continuous (fun t : ℝ => W (t • x) * (t * raySlope h (s x) t)) :=
    (d.comp (continuous_id.smul continuous_const)).mul (continuous_id.mul i)
  calc
    m * a = ∫ t in Icc a b, (m * a) * raySlope h (s x) t := by
      rw [integral_const_mul,slope_integral q.le v j l,mul_one]
    _ ≤ _ := by
      refine integral_mono_ae ((i.integrableOn_Icc).const_mul _) c.integrableOn_Icc ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have n : 0 ≤ raySlope h (s x) t :=
        mul_nonneg (profile_deriv_nonneg _) (div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (p.le.trans ht.1)) (sq_nonneg _)) v.le)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (w _ ht) ht.1 p.le (u.le.trans (w _ ht))) n

end KacLandau.Hard
end

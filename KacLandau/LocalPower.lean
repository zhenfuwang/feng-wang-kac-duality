import KacLandau.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Local singularities and integrable weights on velocity space -/

noncomputable section
open MeasureTheory Metric Set Real
namespace KacLandau

theorem dim_three : Module.finrank ℝ Velocity = 3 := by simp [Velocity,Axis]

def localPow (a : ℝ) (z : Velocity) :=
  (ball (0 : Velocity) 1).indicator (fun x => ‖x‖ ^ a) z

@[fun_prop] theorem localPow_meas (a : ℝ) : Measurable (localPow a) :=
  (measurable_id.norm.pow_const _).indicator measurableSet_ball

theorem localPow_nn (a : ℝ) (z : Velocity) : 0 ≤ localPow a z :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem localPow_int {a : ℝ} (ha : -3 < a) : Integrable (localPow a) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (α := -a) (C := 1)
    (by rw [dim_three]; decide) (by rw [dim_three]; push_cast; linarith) ?_
    (measurable_id.norm.pow_const _).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [neg_neg,one_mul,Real.norm_of_nonneg (by positivity)]

abbrev singular := localPow (-2)
theorem singular_int : Integrable singular := localPow_int (by norm_num)

theorem singular_nn (z) : 0 ≤ singular z := localPow_nn _ _

theorem singular_value {z : Velocity} (h : ‖z‖ < 1) :
    singular z = ‖z‖ ^ (-2:ℝ) := indicator_of_mem (mem_ball_zero_iff.mpr h) _

theorem singular_zero : singular 0 = 0 := by
  rw [singular_value (by simp),norm_zero,zero_rpow (by norm_num)]

/-- Dominating all local singularities, including the Coulomb drift. -/
theorem power_near {z : Velocity} {p : ℝ} (a : -2 ≤ p) (h : ‖z‖ < 1) :
    ‖z‖ ^ p ≤ 1 + singular z := by
  by_cases e : z = 0
  · subst z; rw [norm_zero,singular_zero,add_zero]
    by_cases d : p = 0
    · simp [d]
    rw [zero_rpow d]; norm_num
  rw [singular_value h]
  exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr e) h.le a).trans
    (le_add_of_nonneg_left one_pos.le)

def size (v : Velocity) := 1 + kinetic v

theorem size_ge (v) : 1 ≤ size v := le_add_of_nonneg_right (kinetic_nn v)
theorem size_pos (v) : 0 < size v := one_pos.trans_le (size_ge _)
theorem norm_le_size (v) : ‖v‖ ≤ size v := by
  unfold size kinetic
  nlinarith [sq_nonneg (‖v‖ - 1/2)]

@[fun_prop] theorem size_cont : Continuous size := continuous_const.add kinetic_cont

def decay (v : Velocity) := 1 / size v ^ 2

theorem decay_pos (v) : 0 < decay v := div_pos one_pos (pow_pos (size_pos v) _)

theorem decay_le (v) : decay v ≤ 1 :=
  (div_le_one (pow_pos (size_pos _) _)).mpr (one_le_pow₀ (size_ge _))

@[fun_prop] theorem decay_cont : Continuous decay :=
  continuous_const.div (size_cont.pow _) (fun v => (pow_pos (size_pos v) _).ne')

theorem decay_int : Integrable decay := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Velocity)) (r := 4)
    (by rw [dim_three]; norm_num)
  have e (v) : (1 + ‖v‖ ^ 2) ^ (-(4:ℝ) / 2) = decay v := by
    rw [show -(4:ℝ)/2 = -2 by norm_num,Real.rpow_neg (by positivity),Real.rpow_two]
    simp [decay,size,kinetic]
  simp_rw [e] at h
  exact h

def normZ := ∫ x, decay x
theorem normZ_pos : 0 < normZ :=
  integral_pos_of_integrable_nonneg_nonzero decay_cont decay_int
    (fun v => (decay_pos v).le) (decay_pos 0).ne'

def basePDF : PDF Velocity where
  val x := decay x / normZ
  meas := decay_cont.measurable.div_const _
  nonneg x := div_nonneg (decay_pos x).le normZ_pos.le
  int := decay_int.div_const _
  mass := by rw [integral_div]; exact div_self normZ_pos.ne'

end KacLandau
end

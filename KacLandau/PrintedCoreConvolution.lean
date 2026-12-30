import KacLandau.PrintedCoreKernel

/-! # Relative derivative bounds survive convolution against probability measures -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

open ContinuousLinearMap

def conv (P η : PDF Velocity) : PDF Velocity where
  val := P.val ⋆[mul ℝ ℝ] η.val
  meas := by
    have j : Measurable (fun x : Velocity × Velocity => P x.2 * η (x.1 - x.2)) := by fun_prop
    exact (j.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  nonneg _ := integral_nonneg fun _ => mul_nonneg (P.nonneg _) (η.nonneg _)
  int := P.int.integrable_convolution (mul ℝ ℝ) η.int
  mass := by
    rw [integral_convolution _ P.int η.int,P.mass,η.mass]
    exact one_mul _

variable {η : PDF Velocity} {C : ℝ} (k : Kernel η C) (P : PDF Velocity)

theorem conv_apply (P η : PDF Velocity) (v) :
    conv P η v = ∫ u, η (v-u) ∂P.prob := by
  rw [PDF.expect]
  rfl

private theorem convolution_dx (i : Axis) {g : Velocity → ℝ} (d : ContDiff ℝ ∞ g)
    (u : HasCompactSupport g) :
    dx i (P.val ⋆[mul ℝ ℝ] g) = P.val ⋆[mul ℝ ℝ] dx i g := by
  funext x
  have t : ContDiff ℝ 1 g := d.of_le (by simp)
  rw [dx,dir,(u.hasFDerivAt_convolution_right (mul ℝ ℝ) P.int.locallyIntegrable t x).fderiv,
    convolution_precompR_apply _ P.int.locallyIntegrable (u.fderiv ℝ)
      (t.continuous_fderiv (by decide))]
  rfl

include k

theorem conv_smooth : ContDiff ℝ ∞ (conv P η).val :=
  k.compact.contDiff_convolution_right (mul ℝ ℝ) P.int.locallyIntegrable k.smooth

theorem conv_D (l : List Axis) (x : Velocity) :
    D l (conv P η).val x = ∫ u, D l η.val (x-u) ∂P.prob := by
  have h : D l (conv P η).val = P.val ⋆[mul ℝ ℝ] D l η.val := by
    induction l with
    | nil => rfl
    | cons i l a =>
      rw [D_cons,a,D_cons]
      exact convolution_dx P i (smooth_D k.smooth _) (compact_D k.compact _)
  rw [h,PDF.expect]
  rfl

theorem conv_cap (x) : conv P η x ≤ C := by
  rw [conv_apply]
  refine (le_abs_self _).trans ?_
  simpa using norm_integral_le_of_norm_le_const
    (μ := P.prob) (f := fun u => η (x-u)) (C := C) (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (η.nonneg _)]
      exact k.cap _)

theorem conv_slope (i x) : |dx i (conv P η).val x| ≤ C := by
  change |D [i] (conv P η).val x| ≤ C
  rw [conv_D k]
  simpa using
    norm_integral_le_of_norm_le_const (μ := P.prob) (f := fun u => D [i] η.val (x-u))
      (C := C) (ae_of_all _ fun u => k.slope i _)

theorem conv_rel (l : List Axis) (b : l.length ≤ 4) {ρ : ℝ} (u : 0 ≤ ρ) (x) :
    ρ^l.length * |D l (conv P η).val x| ≤ C * (conv P η x + ρ^288) := by
  have a : Integrable (fun v => η (x-v)) P.prob :=
    (k.smooth.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (k.compact.comp_homeomorph (Homeomorph.subLeft x))
  have i : Integrable (fun v => D l η.val (x-v)) P.prob :=
    ((smooth_D k.smooth l).continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((compact_D k.compact l).comp_homeomorph (Homeomorph.subLeft x))
  rw [conv_D k,conv_apply]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (pow_nonneg u l.length)).trans ?_
  rw [← integral_const_mul]
  exact (integral_mono (i.abs.const_mul _) ((a.fun_add (integrable_const _)).const_mul C)
    (fun v => k.rel l b ρ u _)).trans_eq (by
      rw [integral_const_mul,integral_add a (integrable_const _)]
      simp)

end KacLandau.Appendix.Printed.Core
end

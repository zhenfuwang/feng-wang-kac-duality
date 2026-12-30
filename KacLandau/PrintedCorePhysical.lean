import KacLandau.PrintedCorePacket
import KacLandau.HardNormal

/-! # Exact recovery of the physical convolution and the energy normalization -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

open HardScale ContinuousLinearMap

variable {η P : PDF Velocity} {C ε : ℝ}

theorem convolution_rescale (η R : PDF Velocity) (h : 0 < ε) (x : Velocity) :
    conv R η x = ε^3 * ((dilate h R).val ⋆[mul ℝ ℝ] (dilate h η).val) (ε • x) := by
  change _ = ε^3 * ∫ v, dilate h R v * dilate h η (ε • x - v)
  rw [← PDF.expect,dilate_expect,conv_apply,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change η (x-v) = ε^3 * dilate h η (ε • x - ε • v)
  rw [dilate_apply,← smul_sub,inv_smul_smul₀ h.ne',← mul_assoc,
    show Module.finrank ℝ Velocity = 3 by simp [Velocity,Axis],
    mul_inv_cancel₀ (pow_ne_zero _ h.ne'),one_mul]

theorem conv_mix (k : Kernel η C) (Q : PDF Velocity) (u : ε^8 ∈ Icc (0:ℝ) 1) (x) :
    main (conv P η) ε x + correction (conv Q η) ε x = conv (mix u P Q) η x := by
  have i (R : PDF Velocity) : Integrable (fun v => R v * η (x-v)) :=
    k.compact.convolutionExists_right (mul ℝ ℝ) R.int.locallyIntegrable k.smooth.continuous x
  simp only [main,correction,conv_apply,PDF.expect,mix_apply,add_mul,mul_assoc]
  rw [integral_add ((i P).const_mul _) ((i Q).const_mul _),integral_const_mul,integral_const_mul]

theorem physical (k : Kernel η C) (d : Seed P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ h : 0 < ε, ∃ Q R : PDF Velocity,
      ContDiff ℝ ∞ R.val ∧ HasCompactSupport R.val ∧ NormalEnergy R ∧
      (∫ v : Velocity, v ∂R.prob) = 0 ∧
      ∀ x, main (conv P η) ε x + correction (conv Q η) ε x =
        ε^3 * (R.val ⋆[mul ℝ ℝ] (dilate h η).val) (ε • x) := by
  filter_upwards [correct_energy d.smooth d.compact,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)]
    with ε he le
  intro h
  have u : ε^8 ∈ Icc (0:ℝ) 1 := ⟨by positivity,pow_le_one₀ h.le le.le⟩
  obtain ⟨L,l,_,z⟩ := he h u (pow_pos h 8)
  let Q := dilate l P
  let T := mix u P Q
  have dt : ContDiff ℝ ∞ T.val := mix_smooth u d.smooth (dilate_smooth l d.smooth)
  have kt : HasCompactSupport T.val := d.compact.mul_left.add (dilate_compact l d.compact).mul_left
  have ev (v : Velocity) : dilate h T (-v) = dilate h T v := by
    simp only [Q,T,dilate_apply,mix_apply,smul_neg,d.even]
  exact ⟨Q,dilate h T,dilate_smooth h dt,dilate_compact h kt,z,even_mean ev,
    fun x => (conv_mix k Q u x).trans (convolution_rescale η T h x)⟩

end KacLandau.Appendix.Printed.Core
end

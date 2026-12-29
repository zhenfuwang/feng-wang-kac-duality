import KacLandau.Gaussian

/-!
# Appendix A. The mass of the displayed regularization

Write g for the nonnegative convolution in the formula for the initial
data. The additive ε on the ball of radius 1/ε alone contributes a mass
of order ε⁻² in three dimensions. We record the obstruction separately
from the normalized approximation used below.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace KacLandau.Appendix

def printedInitial (χ : ℝ → ℝ) (g : Velocity → ℝ) (ε : ℝ) (v : Velocity) :=
  (g v + ε) * (1 - χ (ε * ‖v‖) + χ (ε * ‖v‖) * Real.exp (-(‖v‖ ^ 2)))

variable {χ : ℝ → ℝ}

theorem printed_mass_lower (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0)
    (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    {g : Velocity → ℝ} (p : ∀ v, 0 ≤ g v) {ε : ℝ} (h : 0 < ε)
    (i : Integrable (printedInitial χ g ε)) :
    volume.real (ball (0:Velocity) 1) * (ε⁻¹)^2 ≤ ∫ v, printedInitial χ g ε v := by
  let B := ball (0:Velocity) ε⁻¹
  have l (v) : 0 ≤ printedInitial χ g ε v := by
    obtain ⟨a,b⟩ := bound (ε * ‖v‖) (by positivity)
    exact mul_nonneg (add_nonneg (p v) h.le)
      (add_nonneg (sub_nonneg.mpr b) (mul_nonneg a (Real.exp_pos _).le))
  have a : (∫ _ in B, ε) ≤ ∫ v, printedInitial χ g ε v := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono_of_nonneg (ae_of_all _ fun v => indicator_nonneg (fun _ _ => h.le) v)
      i (ae_of_all _ fun v => ?_)
    by_cases e : v ∈ ball (0:Velocity) ε⁻¹
    · have b := (mem_ball_zero_iff.mp e).le
      have q := cut (ε * ‖v‖) ⟨by positivity,by
        rw [mul_comm]
        simpa using (mul_le_mul_of_nonneg_right b h.le).trans_eq (inv_mul_cancel₀ h.ne')⟩
      simp [indicator_of_mem e,printedInitial,q,p v]
    · simpa [indicator_of_notMem e] using l v
  refine le_trans (le_of_eq ?_) a
  have d : Module.finrank ℝ Velocity = 3 := by simp [Velocity,Axis]
  unfold B
  rw [setIntegral_const,smul_eq_mul,measureReal_def,measureReal_def,
    Measure.addHaar_ball_of_pos _ _ (inv_pos.mpr h),d,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem printed_mass_diverges (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0)
    (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    {g : ℝ → Velocity → ℝ} (p : ∀ ε, 0 < ε → ∀ v, 0 ≤ g ε v)
    (i : ∀ ε, 0 < ε → Integrable (printedInitial χ (g ε) ε)) :
    Tendsto (fun ε => ∫ v, printedInitial χ (g ε) ε v) (𝓝[>] 0) atTop := by
  have c : 0 < volume.real (ball (0:Velocity) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have r : Tendsto (fun ε : ℝ => (ε⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ (r.const_mul_atTop c)
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact printed_mass_lower cut bound (p ε he) he (i ε he)

theorem printed_integrable (d : Continuous χ)
    (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1) (far : ∀ r, 2 ≤ r → χ r = 1)
    {g : Velocity → ℝ} (i : Integrable g) {ε : ℝ} (h : 0 < ε) :
    Integrable (printedInitial χ g ε) := by
  let f := fun v : Velocity => χ (ε * ‖v‖)
  let w := fun v => 1 - f v + f v * Real.exp (-(‖v‖^2))
  have m : Continuous f := d.comp (by fun_prop)
  have r (v) : f v ∈ Icc 0 1 := bound _ (by positivity)
  have c : HasCompactSupport (fun v => 1 - f v) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Velocity) (2/ε)) fun v a => ?_
    rw [mem_closedBall_zero_iff] at a
    exact sub_eq_zero.mpr (far _ (by rw [mul_comm]; exact (div_le_iff₀ h).mp (not_le.mp a).le)).symm
  have a : Integrable (fun v => 1 - f v) :=
    (continuous_const.sub m).integrable_of_hasCompactSupport c
  have e : Integrable (fun v : Velocity => Real.exp (-(‖v‖^2))) := by
    simpa only [kinetic,one_mul] using gaussian_int 1 one_pos
  have k : Integrable w := a.add (e.bdd_mul m.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (r v).1]; exact (r v).2))
  have b (v) : ‖w v‖ ≤ 1 := by
    have l := (r v).1
    have u := (r v).2
    have q := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖v‖))
    unfold w
    rw [Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr u) (mul_nonneg l (Real.exp_pos _).le))]
    linarith [mul_le_of_le_one_right l q]
  unfold printedInitial
  simpa only [add_mul,Pi.add_def,w,f] using
    (i.mul_bdd k.aestronglyMeasurable (ae_of_all _ b)).add (k.const_mul ε)

/-- Every family of nonnegative integrable mollifications has the same
mass obstruction, regardless of the particular mollifier used. -/
theorem printed_mass_obstruction (d : Continuous χ)
    (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    (far : ∀ r, 2 ≤ r → χ r = 1) {g : ℝ → Velocity → ℝ}
    (p : ∀ ε, 0 < ε → ∀ v, 0 ≤ g ε v) (i : ∀ ε, 0 < ε → Integrable (g ε)) :
    Tendsto (fun ε => ∫ v, printedInitial χ (g ε) ε v) (𝓝[>] 0) atTop :=
  printed_mass_diverges cut bound p fun ε h => printed_integrable d bound far (i ε h) h

end KacLandau.Appendix
end

import KacLandau.HardAngularBasic

/-! # Averaging over dilations on a fixed block of rays -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

open Module

/-- An integral lower bound on each of a set of rays yields a lower bound
in the full configuration space. The Jacobian is in dimension six. -/
theorem ray_comparison {K : Set (Config 2)} (k : IsCompact K)
    {a b m : ℝ} (p : 0 < a) (q : a < b)
    {G : Config 2 → ℝ} (d : Continuous G) (l : HasCompactSupport G)
    (n : ∀ x, 0 ≤ G x) (lower : ∀ x ∈ K, m ≤ ∫ t in Icc a b, G (t • x)) :
    volume.real K * m / ((b-a) * (a ^ finrank ℝ (Config 2))⁻¹) ≤ ∫ x, G x := by
  have ab := sub_pos.mpr q
  rw [div_le_iff₀ (by positivity),mul_comm (∫ x, G x),mul_assoc]
  have f : Integrable (Function.uncurry (fun (x : Config 2) (t : ℝ) => G (t • x)))
      ((volume.restrict K).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (k.prod isCompact_Icc)
      (d.comp (continuous_snd.smul continuous_fst)).continuousOn
  have h : volume.real K * m ≤ ∫ x in K, ∫ t in Icc a b, G (t • x) := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_mono_ae (integrableOn_const k.measure_lt_top.ne) f.integral_prod_left
      ((ae_restrict_mem k.measurableSet).mono lower)
  rw [integral_integral_swap f] at h
  refine h.trans ?_
  conv_rhs => rw [← max_eq_left ab.le,← Real.volume_real_Icc,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae f.integral_prod_right
    (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have pt := p.trans_le ht.1
  have i : Integrable (fun x => G (t • x)) :=
    (d.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (l.comp_smul pt.ne')
  refine (setIntegral_le_integral i (ae_of_all _ fun x => n _)).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg volume G t (hR := pt.le),smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos p _) (pow_le_pow_left₀ p.le ht.1 _))
    (integral_nonneg n)

end KacLandau.Hard
end

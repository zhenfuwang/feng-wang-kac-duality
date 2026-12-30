import KacLandau.JointFisherRecovery

/-! # Identification with the classical joint Fisher integral, finite or infinite -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher

theorem recover_nn (h : ContDiff ℝ 2 P.val) (k : ℕ) (x : Config n) :
    0 ≤ payoff P (recover h k) x := by
  rw [recover_eq]
  obtain ⟨u,v⟩ := fraction_bounds P k x
  exact mul_nonneg (by nlinarith) (density_nn _ _)

theorem recover_lim (h : ContDiff ℝ 2 P.val) (x : Config n) :
    Tendsto (fun k => payoff P (recover h k) x) atTop (𝓝 (density P x)) := by
  simp_rw [recover_eq]
  rcases (P.nonneg x).eq_or_lt with e|e
  · simp [density,e.symm]
  have r : Tendsto (fun k => shellCut k x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (energy x))]
      with k b
    symm
    refine (shellBump k).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    exact b.trans (le_add_of_nonneg_right zero_le_one)
  have d : Tendsto (fun k => fraction P k x) atTop (𝓝 1) := by
    have z := radius_lim.const_add (P x)
    rw [add_zero] at z
    simpa only [fraction,Pi.div_apply,div_self e.ne',one_mul] using
      r.mul ((tendsto_const_nhds (x := P x)).div z e.ne')
  simpa only [show (2:ℝ)*1-1^2 = 1 by norm_num,one_mul] using
    ((d.const_mul 2).sub (d.pow 2)).mul_const (density P x)

theorem upper (h : ContDiff ℝ 1 P.val) :
    P.jointFisher ≤ ∫⁻ x, ENNReal.ofReal (density P x) := by
  apply iSup_le
  intro v
  obtain ⟨i,e⟩ := payoff_int h v
  rw [e]
  refine (ENNReal.ofReal_le_ofReal
    (integral_mono i i.pos_part (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i.pos_part (ae_of_all _ fun _ => le_max_right _ _)]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (max_le (payoff_le _ _ _) (density_nn _ x))

theorem lower (h : ContDiff ℝ 2 P.val) :
    (∫⁻ x, ENNReal.ofReal (density P x)) ≤ P.jointFisher := by
  let G (k : ℕ) (x : Config n) := ENNReal.ofReal (payoff P (recover h k) x)
  have i (k) := payoff_int (h.of_le (by decide)) (recover h k)
  have b (k) : AEMeasurable (G k) volume := (i k).1.aemeasurable.ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) b).trans
    (liminf_le_of_le (h := ?_)))
  · refine lintegral_mono fun x => le_of_eq ?_
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (recover_lim h x)).liminf_eq).symm
  intro r y
  obtain ⟨k,a⟩ := y.exists
  refine a.trans ?_
  unfold G
  rw [← ofReal_integral_eq_lintegral_ofReal (i k).1 (ae_of_all _ (recover_nn h k)),← (i k).2]
  exact le_iSup (fun v : Field n => ENNReal.ofReal (∫ x, integrand v x ∂P.prob)) (recover h k)

end JointFisher
open JointFisher

/-- For a C² density the variational definition agrees with the classical
integral of |∇P|²/P, even at a vacuum or if the integral diverges. -/
theorem PDF.jointFisher_eq_lintegral (h : ContDiff ℝ 2 P.val) :
    P.jointFisher = ∫⁻ x, ENNReal.ofReal (density P x) :=
  le_antisymm (upper (h.of_le (by decide))) (lower h)

/-- Equivalent score formulation on the particle probability space. -/
theorem PDF.jointFisher_eq_score (h : ContDiff ℝ 2 P.val) :
    P.jointFisher = ∫⁻ x, ENNReal.ofReal (∑ i, (derivative P i x / P x)^2) ∂P.prob := by
  rw [PDF.jointFisher_eq_lintegral h,PDF.prob,lintegral_withDensity_eq_lintegral_mul_non_measurable
    _ P.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (P.nonneg x),Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (P.nonneg x).eq_or_lt with e|e
  · simp [e.symm]
  field_simp

end KacLandau
end

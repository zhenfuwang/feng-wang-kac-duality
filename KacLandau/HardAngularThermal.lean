import KacLandau.JointFullEnhanced
import KacLandau.EntropyBalance
import KacLandau.HardAngularBasic

/-! # Detecting strict Fisher growth at finite values

The entropy balance supplies integrability of the Euclidean Fisher density
in space-time. Continuity of the compact variational tests then lets us
move a strict inequality to an earlier time with finite Fisher information.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hard
open JointFisher Barrier Parabolic.Interior

variable {n : ℕ} {γ ε t : ℝ} {F : ℝ → PDF (Config n)}

/-- Positive viscosity controls the complete Fisher information for almost
every time, without a logarithmic slope assumption on the cutoff. -/
theorem fisher_ae (a : Enhanced γ ε Appendix.cutoffProfile (fun t => (F t).val))
    (p : 0 < ε) (m : Integrable energy (F 0).prob)
    (b : ∀ t ≥ 0, ∀ x, 0 < F t x) (ht : 0 < t) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), (F r).jointFisher ≠ ⊤ := by
  have cut : Entropy.Cut Appendix.cutoffProfile :=
    ⟨Appendix.profile_truncation,Appendix.profile_smooth.continuous,
      fun r hr _ => Appendix.profile_zero r hr⟩
  have flow : Entropy.Flow γ ε Appendix.cutoffProfile t F :=
    ⟨cut,p,a.classical t,a.rhs.mono (Set.prod_mono Icc_subset_Ici_self (Subset.refl _)),
      fun r hr => b r hr.1,m⟩
  have i := flow.thermal_finite (right_mem_Icc.mpr ht.le)
  simp only [Entropy.cylinder,Angular.Full.Trajectory.thermal_eq] at i
  filter_upwards [i.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with r hr h
  rw [PDF.jointFisher_eq_lintegral (flow.pde.smooth r h),
    ← ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ (density_nn _))]
  exact ENNReal.ofReal_ne_top

private theorem left_limit {χ : ℝ → ℝ}
    (a : ClassicalSolution γ ε χ t (fun r => (F r).val)) (ht : 0 < t) (v : Field n) :
    Tendsto (fun r => ∫ x, integrand v x ∂(F r).prob)
      (𝓝[<] t) (𝓝 (∫ x, integrand v x ∂(F t).prob)) := by
  obtain ⟨M,u⟩ := a.bounded
  simp_rw [PDF.expect]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => M * ‖integrand v x‖)
    (Eventually.of_forall fun r => ((F r).meas.mul (integrand_cont v).measurable).aestronglyMeasurable)
    ?_ ((integrand_int v).norm.const_mul M) ?_
  · have q : ∀ᶠ r in 𝓝[<] t, r ∈ Icc 0 t :=
      mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0,ht,Ioo_subset_Icc_self⟩
    exact q.mono fun r h => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs (F r x)]
      exact mul_le_mul_of_nonneg_right (u r h x) (norm_nonneg _)
  exact ae_of_all _ fun x =>
    ((a.equation t (right_mem_Ioc.mpr ht) x).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).mul_const _

/-- The strict increase can always be witnessed between finite values. -/
theorem finite_before (a : Enhanced γ ε Appendix.cutoffProfile (fun t => (F t).val))
    (p : 0 < ε) (m : Integrable energy (F 0).prob)
    (b : ∀ t ≥ 0, ∀ x, 0 < F t x) (ht : 0 < t) {C : ENNReal}
    (h : C < (F t).jointFisher) :
    ∃ r ∈ Ioo 0 t, C < (F r).jointFisher ∧ (F r).jointFisher ≠ ⊤ := by
  obtain ⟨v,hv⟩ := lt_iSup_iff.mp h
  have q := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (left_limit (F := F) (a.classical t) ht v)).eventually (lt_mem_nhds hv)
  obtain ⟨u,hu,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp q
  have pos : volume (Ioo (max 0 u) t) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (max_lt ht hu))
  have : NeZero (volume.restrict (Ioo (max 0 u) t)) :=
    ⟨fun e => pos (Measure.restrict_eq_zero.mp e)⟩
  have r : Ioo (max 0 u) t ⊆ Ioc 0 t :=
    fun _ hy => ⟨(max_lt_iff.mp hy.1).1,hy.2.le⟩
  obtain ⟨s,hs,fin⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset r (fisher_ae a p m b ht))).exists
  have gt : C < ENNReal.ofReal (∫ x, integrand v x ∂(F s).prob) :=
    sub (show s ∈ Ioo u t from ⟨(max_lt_iff.mp hs.1).2,hs.2⟩)
  exact ⟨s,⟨(r hs).1,hs.2⟩,gt.trans_le (le_iSup
    (fun w : Field n => ENNReal.ofReal (∫ x, integrand w x ∂(F s).prob)) v),fin⟩

end KacLandau.Hard
end

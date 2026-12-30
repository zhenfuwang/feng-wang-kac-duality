import KacLandau.HardAngularBasic

/-! # The interface has zero six-dimensional volume -/

noncomputable section
open MeasureTheory
namespace KacLandau.Hard

theorem s_ae : ∀ᵐ x : Config 2, s x ≠ 1 := by
  have m : MeasurableSet {u : Velocity × Velocity | ‖u.1 - u.2‖ ^ 2 ≠ 1} :=
    (measurableSet_eq_fun (by fun_prop : Measurable (fun u : Velocity × Velocity =>
      ‖u.1 - u.2‖ ^ 2)) measurable_const).compl
  have h : ∀ᵐ u : Velocity × Velocity, ‖u.1 - u.2‖ ^ 2 ≠ 1 := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume) m).mpr
      (ae_of_all _ fun v => ?_)
    have n : ∀ᵐ w : Velocity, w ∉ Metric.sphere v 1 :=
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure Velocity) v 1)
    refine n.mono fun w hw r => hw ?_
    rw [Metric.mem_sphere,dist_eq_norm,norm_sub_rev]
    change ‖v - w‖ ^ 2 = 1 at r
    nlinarith [norm_nonneg (v - w)]
  exact (measurePreserving_finTwoArrow (volume : Measure Velocity)).quasiMeasurePreserving.ae h

end KacLandau.Hard
end

import KacLandau.CostTime
import KacLandau.Reduction
import KacLandau.ZeroSet

/-! # Square integrability of the collision defect, including the Coulomb case -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau

variable {γ T M N : ℝ} {f : Curve} {a : ScalarField}

theorem Horizon.cost_integrable (h : Horizon γ T M N f a)
    (t : 0 < T) (k : FiniteFisher γ (f 0)) :
    Integrable (fun z : ℝ × (Velocity × Velocity) => costPair γ (f z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  obtain ⟨E,_,d⟩ := h.full t k
  let b : ℕ → Offset := fun n => ⟨shrink n,shrink_pos n⟩
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let u (n : ℕ) (z : ℝ × (Velocity × Velocity)) := (b n).approxCost γ (f z.1) z.2
  have l (n) : Integrable (u n) (μ.prod volume) ∧
      (∫ z, u n z ∂μ.prod volume) ≤ costFactor M N * E := by
    have y := prod_bound (h.ref.cost_space_time (b n) γ T)
      (fun _ => (b n).approxCost_nn _ _ _)
      (Integrable.const_mul (d (b n)).1 (costFactor M N))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        (b n).cost_bound (h.slice ⟨hs.1.le,hs.2⟩) (h.ref.third hs.1) (shrink_le n))
    refine ⟨y.1,y.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (d _).2 (costFactor_nn h.one h.mom.one)
  refine (integral_limit_bound (u := u) ?_ (fun n => (l n).1)
    (fun n => ae_of_all _ fun _ => (b n).approxCost_nn _ _ _) (fun n => (l n).2)).1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := T)))] with z hz
  exact Offset.approx_lim (u := b) shrink_lim (h.ref.profile hz.1) γ _

theorem Reference.pair_estimate (h : Reference γ f a)
    (u : FiniteFisher γ (f 0)) (m : HighMoment γ (f 0)) (t : 0 < T) :
    PairEstimate γ T f a := by
  obtain ⟨M,N,p⟩ := h.horizon m T
  have i := p.cost_integrable t u
  refine ⟨fun _ r => h.marginal r,ae_of_all _ (fun _ r => h.support r.1),?_,?_⟩
  · have k : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (costPair γ (f s)) := i.prod_right_ae
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self k)
  have k : IntegrableOn (fun s => cost γ (f s)) (Ioc 0 T) := i.integral_prod_left
  exact k.mono_set Ioo_subset_Ioc_self

end KacLandau
end

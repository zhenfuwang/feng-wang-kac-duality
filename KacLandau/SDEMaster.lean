import KacLandau.SDEIto
import KacLandau.ShellCut

/-!
# From the stochastic Itô expansion to the weak master equation

The proof takes expectations of the stochastic sums, interchanges time
and probability integrals, and pushes the resulting identities forward
to the laws of the velocities. No equation on the laws is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace KacLandau.SDE.ItoExpansion

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {γ T t : ℝ}
  {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] (h : ItoExpansion γ T V W P)
  {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ)

include h d k in
theorem test_integrable (ht : t ∈ Icc 0 T) : Integrable (φ ∘ V t) P := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous d.continuous
  exact (integrable_const C).mono'
    (d.continuous.measurable.comp_aemeasurable (h.measurable _ ht)).aestronglyMeasurable
    (ae_of_all _ fun ω => b (V t ω))

include h d k in
theorem expectation (ht : t ∈ Icc 0 T) :
    (∫ ω, φ (V t ω) ∂P) = (∫ ω, φ (V 0 ω) ∂P) +
      ∫ s in Ioc 0 t, ∫ ω, generator γ n φ (V s ω) ∂P := by
  have i := h.test_integrable d k ht
  have j := h.test_integrable d k (left_mem_Icc.mpr (ht.1.trans ht.2))
  have g := h.drift φ d k t ht
  have a : Integrable (compensated γ V φ t) P := (i.sub j).sub g.integral_prod_right
  have b := tendsto_integral_of_L1 _ a.aestronglyMeasurable
    (Eventually.of_forall fun m => (h.centered_sum d k ht m).1) (h.formula φ d k t ht)
  have c : (∫ ω, compensated γ V φ t ω ∂P) = 0 := by
    refine tendsto_nhds_unique b ?_
    simp only [(h.centered_sum d k ht _).2]
    exact tendsto_const_nhds
  unfold compensated at c
  erw [integral_sub (i.sub j) g.integral_prod_right,integral_sub i j] at c
  rw [integral_integral_swap (f := fun s ω => generator γ n φ (V s ω)) g]
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp c)

include h in
/-- In the parameter range of the article, bounded densities of the
one-time laws solve the integrated master equation with compact C² tests. -/
theorem master_equation (l : -3 ≤ γ) (u : γ ≤ 1) (p : 0 ≤ T)
    {F : ℝ → PDF (Config n)} {Q : PDF (Config n)}
    (laws : ∀ s ∈ Icc 0 T, HasLaw (V s) (F s).prob P)
    (initial : HasLaw (V 0) Q.prob P)
    (bounded : ∃ M : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x, F s x ≤ M) :
    IntegratedWeak (landauMaster γ n) T Q F := by
  refine ⟨(laws 0 (left_mem_Icc.mpr p)).map_eq.symm.trans initial.map_eq,bounded,?_⟩
  intro ψ dψ kψ
  have e (s) (hs : s ∈ Icc 0 T) :
      (∫ ω, generator γ n ψ (V s ω) ∂P) = ∫ x, landauMaster γ n ψ x ∂(F s).prob := by
    simp only [generator_eq_master]
    exact (laws s hs).integral_comp
      ((master_consistent l u n ψ dψ kψ).int'.aestronglyMeasurable.mono_ac (F s).ac)
  have a (t) (ht : t ≤ T) :
      (fun s => ∫ ω, generator γ n ψ (V s ω) ∂P) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => ∫ x, landauMaster γ n ψ x ∂(F s).prob) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact e s ⟨hs.1.le,hs.2.trans ht⟩
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioc).mpr
    ((h.drift ψ dψ kψ T (right_mem_Icc.mpr p)).integral_prod_left.congr (a T le_rfl)),?_⟩
  intro t ht
  have r := h.expectation dψ kψ ht
  rw [integral_congr_ae (a t ht.2)] at r
  exact ((laws t ht).integral_comp dψ.continuous.aestronglyMeasurable).symm.trans
    (r.trans (congrArg (· + _) (initial.integral_comp dψ.continuous.aestronglyMeasurable)))

end KacLandau.SDE.ItoExpansion
end

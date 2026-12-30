import KacLandau.SDEJointAuxiliary

/-! # Patching local continuous versions and choosing measurable representatives -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {Y : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem patch (h : ∀ k : ℕ, ∃ V : ℝ≥0 → Ω → ℝ,
    (∀ᵐ q ∂μ, Continuous (fun t => V t q)) ∧ ∀ t ≤ (k:ℝ≥0), V t =ᵐ[μ] Y t) :
    ContinuousVersion μ Y := by
  choose V c e using h
  let D := TopologicalSpace.denseSeq ℝ≥0
  have a (k l : ℕ) : ∀ᵐ q ∂μ, ∀ t : ℝ≥0, t ≤ k → t ≤ l → V k t q = V l t q := by
    let f (t : ℝ≥0) := min t (min (k:ℝ≥0) l)
    have z (t) : V k (f t) =ᵐ[μ] V l (f t) :=
      (e _ _ ((min_le_right _ _).trans (min_le_left _ _))).trans
        (e _ _ ((min_le_right _ _).trans (min_le_right _ _))).symm
    filter_upwards [c k,c l,ae_all_iff.mpr (fun i => z (D i))] with q u v r
    have w : Continuous f := continuous_id.min continuous_const
    intro t b g
    have d := (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on
      (p := fun s => V k (f s) q = V l (f s) q) t
        (isClosed_eq (u.comp w) (v.comp w)) r
    simpa only [f,min_eq_left (le_min b g)] using d
  choose K p using (fun t : ℝ≥0 => exists_nat_gt t)
  refine ⟨fun t => V (K t) t,?_,fun t => e _ _ (p t).le⟩
  filter_upwards [ae_all_iff.mpr c,ae_all_iff.mpr fun k => ae_all_iff.mpr (a k)] with q y d
  refine continuous_iff_continuousAt.mpr fun t => ((y (K t)).continuousAt).congr ?_
  filter_upwards [gt_mem_nhds (p t)] with s hs
  exact d _ _ _ hs.le (p s).le

omit [IsProbabilityMeasure μ] in
theorem regularize (h : ContinuousVersion μ Y) (m : ∀ t, Measurable (Y t)) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (V t)) ∧ (∀ t, V t =ᵐ[μ] Y t) ∧
      ∀ q, Continuous (fun t => V t q) := by
  obtain ⟨U,c,e⟩ := h
  let D := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨B,r,b,z⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (c.and (ae_all_iff.mpr (fun k => e (D k)))))
  have g (q) (a : q ∈ Bᶜ) : Continuous (fun t => U t q) ∧ ∀ k, U (D k) q = Y (D k) q :=
    Classical.byContradiction fun v => a (r v)
  refine ⟨fun t => Bᶜ.indicator (U t),fun t => ?_,fun t => ?_,fun q => ?_⟩
  · obtain ⟨f,u,l⟩ := mem_closure_iff_seq_limit.mp (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
    choose k w using u
    refine measurable_of_tendsto_metrizable (fun j => (m (D (k j))).indicator b.compl)
      (tendsto_pi_nhds.mpr fun q => ?_)
    by_cases a : q ∈ Bᶜ
    · simp only [indicator_of_mem a,← (g q a).2]
      exact ((g q a).1.tendsto t).comp (l.congr' (Eventually.of_forall fun i => (w i).symm))
    · simp only [indicator_of_notMem a]
      exact tendsto_const_nhds
  · filter_upwards [ae_iff.mpr (show μ {q | ¬ q ∈ Bᶜ} = 0 by simpa using z),e t] with q a u
    rw [indicator_of_mem a,u]
  · by_cases a : q ∈ Bᶜ
    · simp only [indicator_of_mem a]
      exact (g q a).1
    · simp only [indicator_of_notMem a]
      exact continuous_const

end Terminal
end KacLandau.SDE.Driver
end

import KacLandau.SDEConservation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Removing the energy cutoff from Itô's formula

Uniformly over all time partitions, the compact and unrestricted sums
agree on the event that the initial energy is below the cutoff. This
yields convergence in probability for every C² observable, including
the coordinate functions in the particle SDE.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace KacLandau.SDE

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {γ T t : ℝ}
  {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {φ : Config n → ℝ}

theorem integrand_cut (γ : ℝ) (k : ℕ) (d : ContDiff ℝ 2 φ)
    (c : Channel n) (x : Config n) :
    integrand γ (shellCut k * φ) c x = shellCut k x * integrand γ φ c x := by
  have a : Invariant (shellCut k : Config n → ℝ) := fun l s y => shellCut_hit k l y s
  have b := a.integrand_zero (shellCut_smooth k) γ c x
  unfold integrand at *
  rw [fderiv_mul ((shellCut_smooth k).differentiable (by decide) x)
    (d.differentiable (by decide) x)]
  simp [b]

omit [MeasurableSpace Ω] in
theorem sums_localize (d : ContDiff ℝ 2 φ) (ht : t ∈ Icc 0 T)
    (γ : ℝ) (W : Channel n → ℝ≥0 → Ω → ℝ) (k m : ℕ) (ω : Ω)
    (b : ∀ s ∈ Icc 0 T, shellCut k (V s ω) = 1) :
    stochasticSum γ V W (shellCut k * φ) t m ω = stochasticSum γ V W φ t m ω ∧
    compensated γ V (shellCut k * φ) t ω = compensated γ V φ t ω := by
  constructor
  · refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨p,q,u⟩ := mesh_bounds m r.1 ht
    rw [integrand_cut γ k d,b _ ⟨p,q.trans u⟩,one_mul]
  · simp only [compensated,Pi.mul_apply,b t ht,b 0 (left_mem_Icc.mpr (ht.1.trans ht.2)),
      one_mul,generator_eq_master,shellCut_mul γ k d]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [b s ⟨hs.1.le,hs.2.trans ht.2⟩,one_mul]

namespace ItoExpansion
variable (h : ItoExpansion γ T V W P)
include h

private theorem tail (p : 0 ≤ T) :
    Tendsto (fun k : ℕ => P {ω | (k:ℝ) < energy (V 0 ω)}) atTop (𝓝 0) := by
  let A := fun k : ℕ => {ω | (k:ℝ) < energy (V 0 ω)}
  have m (k) : NullMeasurableSet (A k) P :=
    nullMeasurableSet_lt aemeasurable_const
      (energy_cont.measurable.comp_aemeasurable (h.measurable _ (left_mem_Icc.mpr p)))
  have a : Antitone A := by
    intro i j l ω b
    exact lt_of_le_of_lt (show (i:ℝ) ≤ (j:ℝ) from Nat.cast_le.mpr l) b
  have z : (⋂ k, A k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ω b => ?_
    obtain ⟨k,l⟩ := exists_nat_gt (energy (V 0 ω))
    exact l.not_ge (le_of_lt (mem_iInter.mp b k))
  have y := tendsto_measure_iInter_atTop m a ⟨0,measure_ne_top _ _⟩
  rw [z,measure_empty] at y
  exact y

theorem unrestricted_formula (d : ContDiff ℝ 2 φ) (ht : t ∈ Icc 0 T) :
    TendstoInMeasure P (stochasticSum γ V W φ t) atTop (compensated γ V φ t) := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun u hu => .of_forall fun _ => hu.trans_le bot_le,fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := ((h.tail (ht.1.trans ht.2)).eventually (gt_mem_nhds hb)).exists
  let ψ := shellCut k * φ
  have dψ : ContDiff ℝ 2 ψ := (shellCut_smooth k).mul d
  have kψ : HasCompactSupport ψ := (shellCut_support k).mul_right
  have a : Integrable (compensated γ V ψ t) P :=
    ((h.test_integrable dψ kψ ht).sub
      (h.test_integrable dψ kψ (left_mem_Icc.mpr (ht.1.trans ht.2)))).sub
      (h.drift _ dψ kψ _ ht).integral_prod_right
  have y : TendstoInMeasure P (stochasticSum γ V W ψ t) atTop (compensated γ V ψ t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun m => (h.centered_sum dψ kψ ht m).1.aestronglyMeasurable)
      a.aestronglyMeasurable ?_
    simp only [eLpNorm_one_eq_lintegral_enorm,Pi.sub_apply]
    exact h.formula _ dψ kψ _ ht
  let A := {ω | (k:ℝ) < energy (V 0 ω)}
  have r : P A + 0 < b := by rw [add_zero]; exact hk
  filter_upwards [(tendsto_const_nhds.add (y ε hε)).eventually (gt_mem_nhds r)] with m hm
  refine lt_of_le_of_lt (le_trans ?_ (measure_union_le A _)) hm
  apply measure_mono_ae
  filter_upwards [h.momentum_energy] with ω e
  intro hω
  by_cases l : ω ∈ A
  · exact Or.inl l
  have u (s) (hs : s ∈ Icc 0 T) : shellCut k (V s ω) = 1 := by
    apply (shellBump k).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _),(e s hs).2]
    exact (not_lt.mp l).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨f,g⟩ := sums_localize d ht γ W k m ω u
  right
  change ε ≤ edist (stochasticSum γ V W (shellCut k * φ) t m ω)
    (compensated γ V (shellCut k * φ) t ω)
  rw [f,g]
  exact hω

end ItoExpansion
end KacLandau.SDE
end

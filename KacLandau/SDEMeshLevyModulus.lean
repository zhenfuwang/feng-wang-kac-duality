import KacLandau.SDEMeshLevyTimes

/-! # Dominated convergence against the path modulus -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


namespace Hyp
variable (H : Hyp ℱ X μ V) {f : Ω → ℝ}
include H

omit [IsProbabilityMeasure μ] in
theorem mod_int (b : Integrable f μ) (s t : ℝ≥0) (m : ℕ) :
    Integrable (fun q => weight X s t m q * f q) μ := by
  refine b.bdd_mul (H.weight_meas s t m).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun q => ?_)
  have k := weight_bound X s t m q
  rw [Real.norm_of_nonneg k.1]
  exact k.2

omit [IsProbabilityMeasure μ] in
theorem mod_limit (l : s ≤ t) (b : Integrable f μ) :
    Tendsto (fun m => ∫ q, weight X s t m q * f q ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (μ := μ) Ω ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => (H.mod_int b s t m).1) b.norm (fun m => ae_of_all _ fun q => ?_) ?_
  · have k := weight_bound X s t m q
    rw [norm_mul,Real.norm_of_nonneg k.1]
    exact mul_le_of_le_one_left (norm_nonneg _) k.2
  filter_upwards [H.cont] with q h
  simpa using (weight_lim h l).mul_const (f q)

omit [IsProbabilityMeasure μ] in
theorem weighted_sq_int (s t : ℝ≥0) (m k : ℕ) :
    Integrable (fun q => weight X s t m q * (jump X s t m k q)^2) μ := by
  have b : MemLp (jump X s t m k) 2 μ := (H.square _).sub (H.square _)
  exact H.mod_int ((memLp_two_iff_integrable_sq b.1).mp b) _ _ _
end Hyp

end KacLandau.SDE.Driver.Levy
end

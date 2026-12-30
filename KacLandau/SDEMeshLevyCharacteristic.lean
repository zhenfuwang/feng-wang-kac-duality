import KacLandau.SDEMeshLevyEuler

/-! # Lévy characterization through conditional characteristic functions -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


theorem coefficient_limit (s t : ℝ≥0) (V : ℝ) :
    Tendsto (fun m : ℕ => ((1 - V * mesh s t m / 2 : ℝ) : ℂ)^(m+1))
      atTop (𝓝 (Real.exp (-V * ((t:ℝ)-s) / 2) : ℂ)) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-V * ((t:ℝ)-s) / 2)).comp
    (tendsto_add_atTop_nat 1)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr fun m => ?_
  simp only [Function.comp_apply,Complex.ofReal_pow,Nat.cast_add,Nat.cast_one,mesh]
  congr 2
  ring

/-- A continuous scalar martingale with deterministic conditional
increment variances has the Gaussian conditional characteristic function.
The argument uses only square integrability of the martingale. -/
theorem Hyp.characteristic (H : Hyp ℱ X μ V) (l : s ≤ t) (b : MeasurableSet[ℱ s] B) :
    (∫ q in B, Complex.exp (((X t q - X s q : ℝ) : ℂ) * Complex.I) ∂μ) =
      (μ.real B : ℂ) * (Real.exp (-V * ((t:ℝ)-s)/2) : ℂ) := by
  have a := ((coefficient_limit s t V).mul_const (μ.real B : ℂ)).const_sub
    (expect μ X B s t)
  have c := (H.cost_lim l).const_mul 4
  rw [mul_zero] at c
  have y := le_of_tendsto_of_tendsto a.norm c (H.estimate l b)
  rw [mul_comm]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp y)

end KacLandau.SDE.Driver.Levy
end

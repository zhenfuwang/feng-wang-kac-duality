import KacLandau.SDEMeshLevyWeight

/-! # Orthogonality of the discrete martingale transform -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


variable {F G : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem orthogonal (b : MemLp F 2 μ) (d : MemLp G 2 μ)
    (w : (∫ q, F q * G q ∂μ) = 0) :
    (∫ q, (F q + G q)^2 ∂μ) =
      (∫ q, (F q)^2 ∂μ) + ∫ q, (G q)^2 ∂μ := by
  have i := (memLp_two_iff_integrable_sq b.1).mp b
  have j := (memLp_two_iff_integrable_sq d.1).mp d
  have k : Integrable (fun q => 2 * (F q * G q)) μ := (b.integrable_mul d).const_mul _
  simp_rw [add_sq,mul_assoc]
  have q : Integrable (fun x => F x^2 + 2 * (F x * G x)) μ := i.add k
  rw [integral_add q j,integral_add i k,integral_const_mul,w,mul_zero,add_zero]

namespace Hyp
variable (H : Hyp ℱ X μ V)
include H

theorem increasing (l : s ≤ t) :
    (∫ q, X s q ^ 2 ∂μ) ≤ ∫ q, X t q ^ 2 ∂μ := by
  have b := (H.square t).sub (H.square s)
  have w : (∫ q, (X t - X s) q * X s q ∂μ) = 0 := by
    have c := weighted (b.integrable (by norm_num)) (H.first l)
      (H.adapted s) (b.integrable_mul (H.square s))
    simpa [smul_eq_mul] using c
  have a := orthogonal b (H.square s) w
  simp only [Pi.sub_apply,sub_add_cancel] at a
  rw [a]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

theorem next (l : s ≤ t) (a : StronglyMeasurable[ℱ s] F) (b : MemLp F 2 μ) :
    (∫ q, (F q + (X t q - X s q) * X s q)^2 ∂μ) =
      (∫ q, F q ^ 2 ∂μ) + V * ((t:ℝ)-s) * ∫ q, X s q ^ 2 ∂μ := by
  obtain ⟨m,j⟩ := H.prod_sq l
  rw [← j]
  refine orthogonal b m ?_
  have y : Integrable ((X t - X s) • (F * X s)) μ := by
    refine (b.integrable_mul m).congr (ae_of_all _ fun q => ?_)
    change F q * ((X t q - X s q) * X s q) = (X t q - X s q) * (F q * X s q)
    ring
  have c := weighted (((H.square t).sub (H.square s)).integrable (by norm_num))
    (H.first l) (a.mul (H.adapted s)) y
  rw [zero_smul] at c
  refine Eq.trans (integral_congr_ae ?_) c
  filter_upwards with q
  change F q * ((X t q - X s q) * X s q) = (X t q - X s q) * (F q * X s q)
  ring
end Hyp

end KacLandau.SDE.Driver.Levy
end

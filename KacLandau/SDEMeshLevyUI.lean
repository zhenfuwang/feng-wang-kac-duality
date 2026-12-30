import KacLandau.SDEMeshLevyTransform
import KacLandau.SDEMeshLevyModulus

/-! # Vanishing weighted realized variance with no fourth moment assumption -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


def cost (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (μ : Measure Ω) (m : ℕ) :=
  ∑ k ∈ range (m+1), ∫ q, weight X s t m q * (jump X s t m k q)^2 ∂μ

private theorem young {δ w : ℝ} (p : 0 < δ) (h : w ∈ Icc (0:ℝ) 1) (x y g : ℝ) :
    w * (y^2 - x^2 - 2*g) ≤ w * (y^2 + δ⁻¹) + δ * g^2 := by
  have e := mul_nonneg h.1 (sq_nonneg x)
  have a : w^2 ≤ w := by nlinarith [h.1,h.2]
  apply le_of_mul_le_mul_left _ p
  have q := mul_nonneg p.le e
  have z : δ * (w * (y^2 + δ⁻¹)) = δ*w*y^2 + w := by field_simp
  rw [mul_add δ (w * _),z]
  nlinarith only [q,a,sq_nonneg (δ*g+w)]

namespace Hyp
variable (H : Hyp ℱ X μ V)
include H

theorem cost_bound (l : s ≤ t) (m : ℕ) {δ : ℝ} (p : 0 < δ) :
    cost X s t μ m ≤ (∫ q, weight X s t m q * (X t q ^ 2 + δ⁻¹) ∂μ) +
      δ * (V * ((t:ℝ)-s) * ∫ q, X t q ^ 2 ∂μ) := by
  have i := (memLp_two_iff_integrable_sq (H.square t).1).mp (H.square t)
  have j : Integrable (fun q => X t q ^ 2 + δ⁻¹) μ := i.add (integrable_const _)
  obtain ⟨a,b⟩ := H.uniform l m
  have r := (memLp_two_iff_integrable_sq a.1).mp a
  have u := H.mod_int j s t m
  have v := r.const_mul δ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b p.le))
  have d (k) (_ : k ∈ range (m+1)) := H.weighted_sq_int s t m k
  rw [cost,← integral_finsetSum _ d,← integral_const_mul,← integral_add u v]
  refine integral_mono (integrable_finsetSum _ d) (u.add v) (fun q => ?_)
  simp only [← Finset.mul_sum,squares,time_top]
  exact young p (weight_bound _ _ _ _ _) _ _ _

theorem cost_lim (l : s ≤ t) : Tendsto (cost X s t μ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun m => ha.trans_le (sum_nonneg (fun k _ => integral_nonneg (fun q =>
      mul_nonneg (weight_bound X s t m q).1 (sq_nonneg _))))),fun b hb => ?_⟩
  let C := V * ((t:ℝ)-s) * ∫ q, X t q ^ 2 ∂μ
  let δ := b / (2 * (|C|+1))
  have p : 0 < δ := by unfold δ; positivity
  have w : δ*C < b/2 := by
    have e : δ*(|C|+1) = b/2 := by unfold δ; field_simp
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      ((le_abs_self C).trans_lt (lt_add_one _)) p) e
  have j : Integrable (fun q => X t q ^ 2 + δ⁻¹) μ :=
    ((memLp_two_iff_integrable_sq (H.square t).1).mp (H.square t)).add (integrable_const _)
  filter_upwards [(H.mod_limit l j).eventually (gt_mem_nhds (half_pos hb))] with m hm
  exact lt_of_le_of_lt (H.cost_bound l m p) ((add_lt_add hm w).trans_eq (add_halves b))
end Hyp

end KacLandau.SDE.Driver.Levy
end

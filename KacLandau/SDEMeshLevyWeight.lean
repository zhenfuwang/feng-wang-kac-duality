import KacLandau.SDEMeshLevy

/-! # Unbounded predictable weights in the conditional variance formula -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


variable {D g : Ω → ℝ} {r : ℝ}

theorem weighted_int (d : Integrable D μ) (e : Moment μ ℱ s D r)
    (a : StronglyMeasurable[ℱ s] g) (b : Integrable g μ)
    (p : ∀ q, 0 ≤ D q) (w : ∀ q, 0 ≤ g q) (z : 0 ≤ r) : Integrable (D * g) μ := by
  let S (i : ℕ) := {q | g q ≤ (i:ℝ)}
  have m (i) : MeasurableSet[ℱ s] (S i) := measurableSet_le a.measurable measurable_const
  have m' (i) := ℱ.le s _ (m i)
  have h : AECover μ atTop S :=
    ⟨ae_of_all _ fun q => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g q)),m'⟩
  have j (i) : Integrable (D * (S i).indicator g) μ := by
    rw [mul_comm]
    refine d.bdd_mul ((a.mono (ℱ.le s)).indicator (m' i)).aestronglyMeasurable
      (c := (i:ℝ)) (ae_of_all _ fun q => ?_)
    by_cases k : q ∈ S i
    · rw [indicator_of_mem k,Real.norm_of_nonneg (w q)]
      exact k
    simp [indicator_of_notMem k]
  have eq (i) : (S i).indicator (D*g) = D * (S i).indicator g := by
    funext q
    by_cases k : q ∈ S i <;> simp [k]
  refine h.integrable_of_integral_bounded_of_nonneg_ae (r * ∫ q, g q ∂μ) ?_
    (ae_of_all _ fun q => mul_nonneg (p q) (w q)) ?_
  · intro i
    rw [← integrable_indicator_iff (m' i),eq]
    exact j i
  refine Eventually.of_forall fun i => ?_
  rw [← integral_indicator (m' i),eq]
  exact le_trans (weighted d e (a.indicator (m i)) (j i)).le
    (mul_le_mul_of_nonneg_left (integral_mono (b.indicator (m' i)) b
      (indicator_le_self' (fun q _ => w q))) z)

namespace Hyp
variable (H : Hyp ℱ X μ V)
include H

omit [IsProbabilityMeasure μ] in
theorem first (l : s ≤ t) : Moment μ ℱ s (X t - X s) 0 := by
  intro B h
  rw [mul_zero]
  exact (H.moments s t l B h).1

omit [IsProbabilityMeasure μ] in
theorem second (l : s ≤ t) :
    Moment μ ℱ s ((X t - X s)^2) (V * ((t:ℝ)-s)) :=
  fun B h => (H.moments s t l B h).2

theorem prod_sq (l : s ≤ t) :
    MemLp ((X t - X s) * X s) 2 μ ∧
    (∫ q, ((X t q - X s q) * X s q)^2 ∂μ) =
      V * ((t:ℝ)-s) * ∫ q, (X s q)^2 ∂μ := by
  have b := (H.square t).sub (H.square s)
  have i := (memLp_two_iff_integrable_sq b.1).mp b
  have d := (memLp_two_iff_integrable_sq (H.square s).1).mp (H.square s)
  have a := (H.adapted s).pow 2
  have j := weighted_int i (H.second l) a d (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (mul_nonneg H.pos (sub_nonneg.mpr l))
  constructor
  · rw [memLp_two_iff_integrable_sq (b.1.mul (H.square s).1)]
    simp only [Pi.mul_apply,mul_pow]
    exact j
  simp_rw [mul_pow]
  exact weighted i (H.second l) a j
end Hyp

end KacLandau.SDE.Driver.Levy
end

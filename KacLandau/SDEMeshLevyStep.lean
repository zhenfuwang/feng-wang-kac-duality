import KacLandau.SDEMeshLevyPolynomial
import KacLandau.SDEMeshLevyUI

/-! # Scalar Euler recurrence on the uniform partition -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


def expect (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (B : Set Ω) (s t : ℝ≥0) :=
  ∫ q in B, phase (X t q - X s q) ∂μ

namespace Hyp
variable (H : Hyp ℱ X μ V)
include H

theorem step_estimate (a : s ≤ u) (l : u ≤ t) (b : MeasurableSet[ℱ s] B)
    {R : Ω → ℝ} (i : Integrable R μ)
    (z : ∀ q, ‖phase (X t q - X u q) - polynomial (X t q - X u q)‖ ≤ R q) :
    ‖expect μ X B s t - ((1-V*((t:ℝ)-u)/2 : ℝ) : ℂ) * expect μ X B s u‖ ≤
      ∫ q, R q ∂μ := by
  let G := B.indicator (fun q => phase (X u q - X s q))
  have y : Continuous phase := by unfold phase; fun_prop
  have m : StronglyMeasurable[ℱ u] G :=
    (y.comp_stronglyMeasurable ((H.adapted u).sub ((H.adapted s).mono (ℱ.mono a)))).indicator
      (ℱ.mono a _ b)
  have k (q : Ω) : ‖G q‖ ≤ 1 := by
    by_cases h : q ∈ B <;> simp [G,h,phase_norm]
  have e := phase_estimate ((H.square t).sub (H.square u)) (H.first l) (H.second l) m k i z
  have w : (fun q => G q * phase ((X t - X u) q)) = B.indicator
      (fun q => phase (X t q - X s q)) := by
    funext q
    by_cases h : q ∈ B
    · simp only [G,indicator_of_mem h,Pi.sub_apply,← phase_add]
      congr 1
      ring
    simp [G,h]
  rw [w,integral_indicator (ℱ.le s _ b)] at e
  unfold G at e
  rw [integral_indicator (ℱ.le s _ b)] at e
  exact e

theorem recurrence (l : s ≤ t) (b : MeasurableSet[ℱ s] B) (m k : ℕ) (h : k < m+1) :
    ‖expect μ X B s (time s t m (k+1)) -
      ((1 - V * mesh s t m / 2 : ℝ) : ℂ) * expect μ X B s (time s t m k)‖ ≤
      4 * ∫ q, weight X s t m q * (jump X s t m k q)^2 ∂μ := by
  have a := time_mono l m (Nat.zero_le k)
  rw [time_zero] at a
  have d : time s t m k ≤ time s t m (k+1) := time_mono l m (Nat.le_succ _)
  have e := H.step_estimate a d b ((H.weighted_sq_int s t m k).const_mul 4)
    (taylor_mesh X s t m k h)
  rw [time_gap l,integral_const_mul] at e
  exact e
end Hyp

end KacLandau.SDE.Driver.Levy
end

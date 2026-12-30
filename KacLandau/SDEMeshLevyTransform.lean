import KacLandau.SDEMeshLevyTimes
import KacLandau.SDEMeshLevyOrthogonal

/-! # Uniform second moment estimate for the discrete transform -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


def transform (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m : ℕ) : ℕ → Ω → ℝ :=
  Nat.rec 0 fun k prev => prev + jump X s t m k * X (time s t m k)

omit [MeasurableSpace Ω] in
theorem transform_succ (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m k : ℕ) :
    transform X s t m (k+1) = transform X s t m k + jump X s t m k * X (time s t m k) := rfl

omit [MeasurableSpace Ω] in
theorem squares (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m k : ℕ) (q : Ω) :
    (∑ i ∈ range k, (jump X s t m i q)^2) =
      (X (time s t m k) q)^2 - (X s q)^2 - 2 * transform X s t m k q := by
  induction k with
  | zero => simp [transform,time_zero]
  | succ k ih =>
    rw [sum_range_succ,ih,transform_succ]
    simp only [Pi.add_apply,Pi.mul_apply,jump,Pi.sub_apply]
    ring

namespace Hyp
variable (H : Hyp ℱ X μ V)
include H

theorem transform_bound (l : s ≤ t) (m k : ℕ) (d : k ≤ m+1) :
    let G := transform X s t m k
    let v := time s t m k
    StronglyMeasurable[ℱ v] G ∧ MemLp G 2 μ ∧
    (∫ q, (G q)^2 ∂μ) ≤ V * ((v:ℝ)-s) * ∫ q, X t q ^ 2 ∂μ := by
  induction k with
  | zero =>
    simp only [transform,time_zero]
    exact ⟨stronglyMeasurable_zero,MemLp.zero,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,y⟩ := ih (Nat.le_of_succ_le d)
    have j : time s t m k ≤ time s t m (k+1) := time_mono l m (Nat.le_succ k)
    have e := time_mono l m d
    rw [time_top] at e
    have w := (H.adapted (time s t m k)).mono (ℱ.mono j)
    simp only [transform_succ,Pi.add_apply,Pi.mul_apply,jump,Pi.sub_apply]
    refine ⟨(a.mono (ℱ.mono j)).add (((H.adapted _).sub w).mul w),
      b.add (H.prod_sq j).1,?_⟩
    rw [H.next j a b]
    refine (add_le_add y (mul_le_mul_of_nonneg_left (H.increasing (j.trans e))
      (mul_nonneg H.pos (sub_nonneg.mpr j)))).trans ?_
    have eq (a b c v r : ℝ) : v*(b-a)*r + v*(c-b)*r = v*(c-a)*r := by ring
    exact (eq _ _ _ _ _).le

theorem uniform (l : s ≤ t) (m : ℕ) :
    let G := transform X s t m (m+1)
    MemLp G 2 μ ∧ (∫ q, (G q)^2 ∂μ) ≤ V * ((t:ℝ)-s) * ∫ q, X t q ^ 2 ∂μ := by
  have h := (H.transform_bound l m (m+1) le_rfl).2
  simpa only [time_top] using h
end Hyp

end KacLandau.SDE.Driver.Levy
end

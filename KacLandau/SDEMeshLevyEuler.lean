import KacLandau.SDEMeshLevyStep

/-! # Accumulation of the one-step characteristic function errors -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


private theorem iterate (F : ℕ → ℂ) (D : ℕ → ℝ) {a : ℂ} (b : ‖a‖ ≤ 1)
    (k : ℕ) (e : ∀ i < k, ‖F (i+1) - a * F i‖ ≤ D i) :
    ‖F k - a^k * F 0‖ ≤ ∑ i ∈ range k, D i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show F (k+1) - a^(k+1) * F 0 =
      a * (F k - a^k * F 0) + (F (k+1) - a * F k) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (e _ (Nat.lt_succ_self k)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans
      (ih (fun i h => e i (Nat.lt_succ_of_lt h)))

theorem coeff_bound (l : s ≤ t) (v : 0 ≤ V) :
    ∀ᶠ m in atTop, ‖((1 - V * mesh s t m / 2 : ℝ) : ℂ)‖ ≤ 1 := by
  have h : Tendsto (mesh s t) atTop (𝓝 0) := by
    unfold mesh
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t:ℝ)-s)
  have y := h.const_mul V
  rw [mul_zero] at y
  filter_upwards [y.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2))] with m hm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  have p : 0 ≤ mesh s t m := mesh_nn l m
  constructor <;> linarith [mul_nonneg v p]

theorem Hyp.estimate (H : Hyp ℱ X μ V) (l : s ≤ t) (b : MeasurableSet[ℱ s] B) :
    ∀ᶠ m in atTop,
      ‖expect μ X B s t -
        ((1 - V * mesh s t m / 2 : ℝ) : ℂ)^(m+1) * (μ.real B : ℂ)‖ ≤
        4 * cost X s t μ m := by
  filter_upwards [coeff_bound l H.pos] with m hm
  let F (k) := expect μ X B s (time s t m k)
  have d : expect μ X B s s = (μ.real B : ℂ) := by
    simp [expect,phase,Complex.real_smul]
  have e := iterate F _ hm (m+1) (H.recurrence l b m)
  simpa only [F,time_top,time_zero,d,cost,Finset.mul_sum] using e

end KacLandau.SDE.Driver.Levy
end

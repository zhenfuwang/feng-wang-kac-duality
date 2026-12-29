import KacLandau.HierarchySliceCluster

/-! # Local products identify every weak cluster point at a fixed time -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

theorem orthogonal_roots (h : Regular f a) (p : 0 < T) (m : Measurable w) (i : MemLp w 2)
    (orth : ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
      ∀ {δ L : ℝ}, 0 < δ → δ < T → 0 < L →
      (∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) →
      (∫ x, w x * rootTest f g T x) = 0) :
    ∀ᵐ x, 0 < (f T).tensor n x → w x = 0 := by
  refine patch_thresholds fun L lp => ?_
  let D := (f T).tensor n
  let F (x : Config n) := w x / √(max L (D x))
  have mf : Measurable F := m.div (measurable_const.max D.meas).sqrt
  have j : MemLp F 2 := by
    refine (i.mul_const (√L)⁻¹).mono mf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [show F x = w x * (√(max L (D x)))⁻¹ from div_eq_mul_inv _ _,norm_mul,norm_mul,
      norm_inv,norm_inv,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr lp) (Real.sqrt_le_sqrt (le_max_left _ _))
  have r : ∀ᵐ x, L < D x → F x = 0 := by
    refine patch_separation p h (L := L) (j.locallyIntegrable (by norm_num)) ?_
    intro g prof compact δ dp dt lower
    rw [PDF.expect,← orth g prof compact dp dt lp lower]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases xg : product g x = 0
    · simp [rootTest,xg]
    have m' : L ≤ D x := lower _ (right_mem_Icc.mpr dt.le) x xg
    simp only [rootTest,F]
    rw [max_eq_right m']
    ring
  filter_upwards [r] with x hx px
  have q := hx px
  exact (div_eq_zero_iff.mp q).resolve_right
    (Real.sqrt_pos.mpr (lp.trans_le (le_max_left _ _))).ne'


theorem SliceLimit.support (l : SliceLimit (sequenceAt f Φ σ n τ) w) (i : MemLp w 2) :
    ∀ᵐ x, (f τ).tensor n x = 0 → w x = 0 := by
  let S := {x | (f τ).tensor n x = 0}
  have ms : MeasurableSet S := ((f τ).tensor n).meas (measurableSet_singleton _)
  have d := l _ (i.indicator ms)
  have e : (∫ x, w x * S.indicator w x) = 0 := by
    refine tendsto_nhds_unique d (tendsto_const_nhds.congr fun j => ?_)
    rw [← integral_zero (Config n) ℝ (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases r : x ∈ S
    · have y : (f τ).tensor n x = 0 := r
      simp only [sequenceAt,lift,y,Real.sqrt_zero,zero_mul]
    simp [r]
  have k : ∀ x, 0 ≤ w x * S.indicator w x := by
    intro x
    by_cases r : x ∈ S <;> simp [r,mul_self_nonneg]
  filter_upwards [(integral_eq_zero_iff_of_nonneg k (i.integrable_mul (i.indicator ms))).mp e]
    with x hx hy
  have r : x ∈ S := hy
  rw [indicator_of_mem r] at hx
  exact (mul_eq_zero.mp hx).elim id id

theorem sampled_as_root (g : Factors n) (j : ℕ)
    (pos : ∀ x, product g x ≠ 0 → 0 < (f τ).tensor n x) :
    sampled f Φ g τ (σ j) = ∫ x, sequenceAt f Φ σ n τ j x * rootTest f g τ x := by
  rw [sampled,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [sequenceAt,lift,rootTest]
  by_cases r : product g x = 0
  · simp [r]
  have ne := (Real.sqrt_pos.mpr (pos x r)).ne'
  field_simp


end KacLandau.Hierarchy.Bridge
end

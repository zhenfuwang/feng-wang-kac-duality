import KacLandau.HierarchyPatchRoot

/-! # Weak terminal trace in the moving Hilbert spaces

The ramp identity for localized product tests determines the essential
left limit against every terminal L² test after multiplication by the
square roots of the two densities. There is no lower bound on the entire
density and no regular representative of the limit is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality
variable {T γ M B A : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

def ProductTraces (f : Curve) (T : ℝ) (v : Levels) (n : ℕ) :=
  ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    ∀ {δ L : ℝ}, 0 < δ → δ < T → 0 < L →
    (∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) →
    ∃ Z, WeakTrace δ T (Trace.productPair v g) Z

theorem PatchIdentity.traces (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hn : 0 < n) : ProductTraces f T v n := by
  intro g m _ δ L dp dt lp lower
  obtain ⟨Z,_,j⟩ := split.weak_trace h info moment z c bp bd dual growth w b cap hn g m
    dp dt lp lower
  exact ⟨Z,j⟩

theorem ProductTraces.cluster_zero (e : ProductTraces f T v n)
    (h : Regular f a) (p : 0 < T) (b : bounded f T v)
    {w : Config n → ℝ} (m : Measurable w) (i : MemLp w 2)
    (orth : ∀ u : Config n → ℝ, MemLp u 2 →
      Tendsto (fun t => ∫ x, spatialLift f v n t x * u x) (terminalFilter T) (𝓝 0) →
      (∫ x, w x * u x) = 0) :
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
    obtain ⟨Z,t⟩ := e g prof compact dp dt lp lower
    obtain ⟨q,d⟩ := essential_root_test h p b prof lp lower t
    rw [PDF.expect,← orth _ q d]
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

theorem ProductTraces.fixed_test (e : ProductTraces f T v n)
    (h : Regular f a) (p : 0 < T) (b : bounded f T v)
    {g : Config n → ℝ} (i : MemLp g 2)
    (supp : ∀ᵐ x, (f T).tensor n x = 0 → g x = 0) :
    Tendsto (fun t => ∫ x, spatialLift f v n t x * g x) (terminalFilter T) (𝓝 0) := by
  obtain ⟨_,j⟩ := spatialLift_bound b p n
  refine weak_zero_of_separation j i ?_
  intro w m wi orth
  rw [← integral_zero (Config n) ℝ (μ := volume)]
  refine integral_congr_ae ?_
  filter_upwards [e.cluster_zero h p b m wi orth,supp] with x hw hx
  rcases (((f T).tensor n).nonneg x).eq_or_lt with a'|a'
  · rw [hx a'.symm,mul_zero]
  rw [hw a',zero_mul]

theorem ProductTraces.weak_terminal (e : ProductTraces f T v n)
    (h : Regular f a) (p : 0 < T) (b : bounded f T v)
    (g : Lp ℝ 2 (law n (f T).prob)) :
    Tendsto (fun t => ∫ x, (√((f t).tensor n x) * v n t x) *
      (√((f T).tensor n x) * g x)) (terminalFilter T) (𝓝 0) := by
  have m := lift_slice f (fun _ => g) T (Lp.stronglyMeasurable _).measurable (Lp.memLp _)
  exact e.fixed_test h p b m (ae_of_all _ fun x hx => by
    rw [hx,Real.sqrt_zero,zero_mul])

end KacLandau.Hierarchy.Bridge
end

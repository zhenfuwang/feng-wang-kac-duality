import KacLandau.HierarchyPatchHilbert

/-! # Essential left limits at the terminal time

A pairing with a moving square-integrable test can be replaced by
its terminal test at uniform cost in the weighted slice norm.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {T δ C : ℝ} {n : ℕ} {l : Filter ℝ} {y Z : ℝ → ℝ}
    {V G : ℝ → Config n → ℝ} {g : Config n → ℝ}

/-- The left neighborhood filter with Lebesgue null sets removed. -/
def terminalFilter (T : ℝ) := 𝓝[<] T ⊓ ae volume

instance (T : ℝ) : (terminalFilter T).NeBot := by
  refine inf_neBot_iff.mpr ?_
  intro S hs U hu
  obtain ⟨a,ha,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  have pos : volume (Ioo a T) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha)
  have : NeZero (volume.restrict (Ioo a T)) := ⟨fun e => pos (Measure.restrict_eq_zero.mp e)⟩
  obtain ⟨t,ht,h⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := T))).and
    (ae_restrict_of_ae (show ∀ᵐ t, t ∈ U from hu))).exists
  exact ⟨t,sub ht,h⟩

theorem near_terminal (d : δ < T) : ∀ᶠ t in 𝓝[<] T, t ∈ Icc δ T := by
  exact mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨δ,d,Ioo_subset_Icc_self⟩

theorem terminalFilter_le (d : δ < T) :
    terminalFilter T ≤ ae (volume.restrict (Icc δ T)) := by
  rw [ae_restrict_eq measurableSet_Icc]
  exact le_inf inf_le_right (le_trans inf_le_left (le_principal_iff.mpr (near_terminal d)))

theorem WeakTrace.essential (e : WeakTrace δ T y Z) : Tendsto y (terminalFilter T) (𝓝 0) := by
  have c := e.regular.1.continuousOn
  rw [uIcc_of_le e.lt.le] at c
  have d := (c _ (right_mem_Icc.mpr e.lt.le)).tendsto
  rw [e.regular.2.1] at d
  have j : terminalFilter T ≤ 𝓝[Icc δ T] T :=
    le_trans inf_le_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (near_terminal e.lt)))
  exact (d.mono_left j).congr' (e.representative.symm.filter_mono (terminalFilter_le e.lt))

theorem moving_test_limit {value : ℝ}
    (b : ∀ᶠ t in l, MemLp (V t) 2 ∧ (∫ x, V t x ^ 2) ≤ C^2)
    (h : ∀ᶠ t in l, MemLp (G t) 2) (i : MemLp g 2)
    (d : Tendsto (fun t => ∫ x, (g x - G t x)^2) l (𝓝 0))
    (lim : Tendsto (fun t => ∫ x, V t x * G t x) l (𝓝 value)) :
    Tendsto (fun t => ∫ x, V t x * g x) l (𝓝 value) := by
  have e : Tendsto (fun t => ∫ x, V t x * (g x - G t x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have j := d.sqrt.const_mul |C|
    rw [Real.sqrt_zero,mul_zero] at j
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ j
    filter_upwards [b,h] with t ht wt
    have k := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := V t) (g := g - G t) (μ := volume)
      (by simpa only [ENNReal.ofReal_ofNat] using ht.1)
      (by simpa only [ENNReal.ofReal_ofNat] using i.sub wt)
    have q := Real.sqrt_le_sqrt ht.2
    rw [Real.sqrt_sq_eq_abs] at q
    refine (norm_integral_le_integral_norm _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg _)))
    simpa only [norm_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,
      Pi.sub_apply] using k
  have j := e.add lim
  rw [zero_add] at j
  refine j.congr' ?_
  filter_upwards [b,h] with t ht wt
  simp_rw [mul_sub]
  erw [integral_sub (ht.1.integrable_mul i) (ht.1.integrable_mul wt),sub_add_cancel]
  rfl

theorem moving_test
    (b : ∀ᶠ t in l, MemLp (V t) 2 ∧ (∫ x, V t x ^ 2) ≤ C^2)
    (h : ∀ᶠ t in l, MemLp (G t) 2) (i : MemLp g 2)
    (d : Tendsto (fun t => ∫ x, (g x - G t x)^2) l (𝓝 0))
    (lim : Tendsto (fun t => ∫ x, V t x * G t x) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, V t x * g x) l (𝓝 0) :=
  moving_test_limit b h i d lim

end KacLandau.Hierarchy.Bridge
end

import KacLandau.HierarchyProductDensity

/-! # One-sided finite differences for merely integrable energies -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Difference

variable {D T t : ℝ} {F G B : ℝ → ℝ}

def diff (F : ℝ → ℝ) (j : ℕ) (t : ℝ) := (F (t + radius j) - F t) / radius j

theorem shift (t : ℝ) : Tendsto (fun j => t + radius j) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => lt_add_of_pos_right _ (radius_pos j)⟩
  simpa using radius_lim.const_add t

theorem diff_limit {r : ℝ} (p : HasDerivAt F r t) :
    Tendsto (fun j => diff F j t) atTop (𝓝 r) := by
  have k := (hasDerivAt_iff_tendsto_slope_left_right.mp p).2.comp (shift t)
  simpa only [Function.comp_def,slope_def_field,add_sub_cancel_left,diff] using k

theorem integrated (i : IntervalIntegrable F volume D (T+1))
    (z : ∀ x, T ≤ x → F x = 0) (ht : t ∈ Ioc D T) (j : ℕ) :
    IntegrableOn (diff F j) (Ioc t T) ∧
      (∫ x in Ioc t T, diff F j x) = -diff (fun u => ∫ x in D..u, F x) j t := by
  let h := radius j
  have a : 0 < h := radius_pos _
  have b : h ≤ 1 := by
    rw [show h = 1 / ((j:ℝ)+1) from rfl,div_le_iff₀ (by positivity)]
    simp
  have q (x) (hx : x ∈ Icc D (T+1)) : IntervalIntegrable F volume D x :=
    i.mono_set (by
      rw [uIcc_of_le hx.1,uIcc_of_le (hx.1.trans hx.2)]
      exact Icc_subset_Icc_right hx.2)
  have jt := q t ⟨ht.1.le,ht.2.trans (lt_add_one T).le⟩
  have kt := q (t+h) ⟨ht.1.le.trans (le_add_of_nonneg_right a.le),add_le_add ht.2 b⟩
  have jT := q T ⟨ht.1.le.trans ht.2,(lt_add_one _).le⟩
  have kT := q (T+h) ⟨(ht.1.le.trans ht.2).trans (le_add_of_nonneg_right a.le),add_le_add le_rfl b⟩
  have v := jt.symm.trans jT
  have w : IntervalIntegrable (fun x => F (x+h)) volume t T := by
    simpa only [add_sub_cancel_right] using (kt.symm.trans kT).comp_add_right h
  have eq : (∫ x in T..T+h, F x) = 0 := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right a.le)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => z x hx.1.le
  have r := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp w
  have s := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp v
  refine ⟨(r.sub s).div_const h,?_⟩
  change (∫ x in Ioc t T, (F (x+h) - F x)/h) = -((_ - _)/h)
  rw [integral_div,integral_sub r s,← intervalIntegral.integral_of_le ht.2,
    ← intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_interval_sub_left kT kt,
    ← intervalIntegral.integral_interval_sub_left jT jt,
    ← intervalIntegral.integral_add_adjacent_intervals jT (jT.symm.trans kT),eq]
  ring

end KacLandau.Hierarchy.Difference
end

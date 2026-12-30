import KacLandau.HierarchyEnergyDifference

/-! # A one-sided chain rule using the lower bound on forward differences

Clip the difference quotient from above at its proposed lower limit.
The clipped functions have an integrable envelope and the integral of
the full difference quotient only depends on the endpoint averages.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Difference

variable {D T t : ℝ} {F G B : ℝ → ℝ}

theorem integrate_lower (dt : D < T) (i : IntervalIntegrable F volume D (T+1))
    (z : ∀ x, T ≤ x → F x = 0)
    (g : IntegrableOn G (Ioc D T)) (b : IntegrableOn B (Ioc D T))
    (lo : ∀ᵐ x ∂volume.restrict (Ioc D T), ∀ j, -G x ≤ diff F j x)
    (lim : ∀ᵐ x ∂volume.restrict (Ioc D T), ∃ r : ℕ → ℝ,
      (∃ a, B x ≤ a ∧ Tendsto r atTop (𝓝 a)) ∧ ∀ j, r j ≤ diff F j x) :
    ∀ᵐ t ∂volume.restrict (Ioc D T), (∫ x in Ioc t T, B x) ≤ -F t := by
  have l := dt.le.trans (lt_add_one T).le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae i.ae_hasDerivAt_integral]
    with t ht d
  rw [uIcc_of_le l] at d
  have k := diff_limit (d ⟨ht.1.le,ht.2.trans (lt_add_one _).le⟩ _ (left_mem_Icc.mpr l))
  have sub := Ioc_subset_Ioc ht.1.le (le_refl T)
  have hi (j) := integrated i z ht j
  let m := volume.restrict (Ioc t T)
  let C (j : ℕ) (x : ℝ) := min (B x) (diff F j x)
  have c (j) : Integrable (C j) m := (b.mono_set sub).integrable.inf (hi j).1
  have a : Tendsto (fun j => ∫ x, C j x ∂m) atTop (𝓝 (∫ x, B x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |B x| + |G x|)
      (fun j => (c j).aestronglyMeasurable)
      ((b.mono_set sub).abs.add (g.mono_set sub).abs) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub lo] with x hx
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_min (by linarith [neg_le_abs (B x),abs_nonneg (G x)])
        (by linarith [hx j,le_abs_self (G x),abs_nonneg (B x)]),
        (min_le_left _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub lim] with x hx
    obtain ⟨r,⟨y,e,u⟩,h⟩ := hx
    have p := (tendsto_const_nhds (x := B x)).min u
    rw [min_eq_left e] at p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le p tendsto_const_nhds
      (fun j => min_le_min le_rfl (h j)) (fun j => min_le_left _ _)
  refine le_of_tendsto_of_tendsto a k.neg (Eventually.of_forall fun j => ?_)
  change (∫ x in Ioc t T, C j x) ≤ -diff _ j t
  rw [← (hi j).2]
  exact integral_mono (c j) (hi j).1 (fun _ => min_le_right _ _)

end KacLandau.Hierarchy.Difference
end

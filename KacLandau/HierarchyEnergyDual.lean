import KacLandau.HierarchyEnergyPrimitive

/-! # Testing a weak time equation by its own spatial slice

There is no differentiability or continuity assumption on the energy.
The fixed test pairings have a common primitive with values in the dual
of a normed space. Zero continuation is used only to cross the terminal
time in the forward difference.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Difference

variable {D T t : ℝ} {F G B : ℝ → ℝ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ → V →L[ℝ] ℝ}

variable {E : ℝ → ℝ} {U : ℝ → V} {N : V → ℝ}

def continuation (T : ℝ) (E : ℝ → ℝ) (s : ℝ) := if s < T then E s else 0

theorem continued (dt : D < T) (i : IntegrableOn E (Ioc D T)) :
    IntervalIntegrable (continuation T E) volume D (T+1) := by
  have l : IntervalIntegrable (continuation T E) volume D T := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le dt.le).mpr i).congr_ae ?_
    rw [uIoc_of_le dt.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ x, x ≠ T by simp [ae_iff])] with x hx ne
    exact (ite_eq_left (lt_of_le_of_ne hx.2 ne)).symm
  apply l.trans
  exact (show IntervalIntegrable (fun _ => (0:ℝ)) volume T (T+1)
    from intervalIntegrable_const).congr_ae (by
      rw [uIoc_of_le (lt_add_one T).le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (ite_eq_right (not_lt.mpr ht.1.le)).symm)

theorem supporting (nn : ∀ w, 0 ≤ N w)
    (pair : ∀ᵐ x ∂volume.restrict (Ioc D T), ∀ w, 2 * primitive T R x w - N w ≤ E x)
    (matchAt : ∀ᵐ x ∂volume.restrict (Ioc D T),
      E x = 2 * primitive T R x (U x) - N (U x)) :
    ∀ᵐ x ∂volume.restrict (Ioc D T), ∀ j, diff (tangent T R (U x)) j x ≤
      diff (fun t => continuation T E t + primitive T (square R) t) j x := by
  have a : ∀ᵐ y ∂volume, D < y → ∀ w, 2 * primitive T R y w - N w ≤ continuation T E y := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp pair] with y h dy w
    by_cases e : y < T
    · simpa only [continuation,e,↓reduceIte] using h ⟨dy,e.le⟩ w
    simp [continuation,e,after (le_of_not_gt e),nn]
  have s := ae_all_iff.mpr fun j =>
    (quasiMeasurePreserving_add_right volume (radius j)).ae a
  filter_upwards [ae_restrict_of_ae s,matchAt,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ x, x ≠ T by simp [ae_iff])] with x h e hx ne j
  have k := h j (hx.1.trans (lt_add_of_pos_right _ (radius_pos j))) (U x)
  apply div_le_div_of_nonneg_right _ (radius_pos j).le
  have eq : continuation T E x = 2 * primitive T R x (U x) - N (U x) :=
    (ite_eq_left (lt_of_le_of_ne hx.2 ne)).trans e
  unfold tangent
  linarith only [eq,k]

theorem dual_tail (dt : D < T)
    (i : IntegrableOn E (Ioc D T)) (b : IntegrableOn B (Ioc D T))
    (j : IntegrableOn R (Ioc D T)) (r : IntegrableOn (square R) (Ioc D T))
    (k : IntegrableOn (fun x => ‖U x‖^2) (Ioc D T))
    (nn : ∀ w, 0 ≤ N w)
    (pair : ∀ᵐ x ∂volume.restrict (Ioc D T), ∀ w, 2 * primitive T R x w - N w ≤ E x)
    (matchAt : ∀ᵐ x ∂volume.restrict (Ioc D T),
      E x = 2 * primitive T R x (U x) - N (U x))
    (cost : ∀ᵐ x ∂volume.restrict (Ioc D T), -B x ≤ 2 * R x (U x)) :
    ∀ᵐ x ∂volume.restrict (Ioc D T), E x ≤ ∫ u in Ioc x T, B u := by
  have s := supporting nn pair matchAt
  let F (t) := continuation T E t + primitive T (square R) t
  have fi : IntervalIntegrable F volume D (T+1) := (continued dt i).add (primitive_int dt r)
  have z (x) (e : T ≤ x) : F x = 0 := by simp [F,continuation,not_lt.mpr e,after e]
  have l : ∀ᵐ x ∂volume.restrict (Ioc D T), (∫ u in Ioc x T, square R u - B u) ≤ -F x := by
    refine integrate_lower dt fi z k (r.sub b) ?_ ?_
    · filter_upwards [s,ae_restrict_mem measurableSet_Ioc] with x hx ex j'
      exact (tangent_lower j r (Ioc_subset_Icc_self ex) (U x) j').trans (hx j')
    filter_upwards [primitive_deriv dt j,primitive_deriv dt r,s,cost] with x a c h u
    have d : HasDerivAt (fun y => primitive T R y (U x)) (R x (U x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (U x)).hasFDerivAt.comp_hasDerivAt _ a
    exact ⟨_,⟨_,by change square R x - B x ≤ 2 * R x (U x) + square R x; linarith only [u],
      diff_limit ((d.const_mul 2).add c)⟩,h⟩
  filter_upwards [l,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ x, x ≠ T by simp [ae_iff])] with x h hx ne
  have sub := Ioc_subset_Ioc hx.1.le (le_refl T)
  rw [integral_sub (r.mono_set sub) (b.mono_set sub)] at h
  simp only [F,continuation,ite_eq_left (lt_of_le_of_ne hx.2 ne),primitive] at h
  linarith only [h]

end KacLandau.Hierarchy.Difference
end

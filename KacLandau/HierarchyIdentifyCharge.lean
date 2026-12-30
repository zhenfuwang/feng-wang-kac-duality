import KacLandau.HierarchyIdentifyPair

/-! # Schur control of the tested charge -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem charge_lp (s : Slice γ M L P) (r : RegularTest γ P w) :
    MemLp (against γ P (split w)) 2 ((law n P.prob).prod P.prob) := by
  obtain ⟨m,⟨B,b⟩,h⟩ := r
  have a : Measurable (split w) := m.comp (split_mp P n).measurable
  have l (z : Config n × Velocity) :
      Tendsto (fun j => -onSlot γ (shrink j) P (split w) z)
        atTop (𝓝 (against γ P (split w) z)) := by
    simpa only [neg_neg,onSlot,split,against] using (charge_test
      (u := fun y => w (prependVelocity y z.1)) (h z.1) z.2).neg
  have j : Measurable (against γ P (split w)) :=
    measurable_of_tendsto_metrizable (fun k => (slot_meas γ (shrink k) P a).neg)
      (tendsto_pi_nhds.mpr l)
  have c := ((size_lp s).comp_measurePreserving
    (measurePreserving_snd (μ := law n P.prob) (ν := P.prob))).const_mul (price M L)
  refine (c.mul_const B).mono j.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  refine le_of_tendsto' (l z).norm fun k => ?_
  rw [norm_neg,Real.norm_eq_abs]
  exact (charge_bounded s ⟨shrink_pos k,shrink_le k⟩
    (g := fun y => w (prependVelocity y z.1))
    (a.comp measurable_prodMk_left)
    (fun y => b (prependVelocity y z.1)) z.2).trans (le_abs_self _)

theorem charge_flat (s : Slice γ M L P) (r : RegularTest γ P w)
    (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob)) :
    Integrable (fun z => split u z * against γ P (split w) z) ((law n P.prob).prod P.prob) ∧
    bilinear γ P u w =
      ∫ z, split u z * against γ P (split w) z ∂(law n P.prob).prod P.prob :=
  ⟨(i.comp_measurePreserving (split_mp P n)).integrable_mul (charge_lp s r),
    bilinear_test s m i r.1 (bounded_mem r.1 r.2.1 P) r.2.1.choose_spec r.2.2⟩

end KacLandau.Hierarchy.Exchange.Identify
end

import KacLandau.HierarchyPatchEnergy

/-! # Terminal averages against the moving product probability

Each bounded measurable spatial test has an integrable pairing. The
average on the last interval converges to zero, even though no value at
the final time was assigned to the weak limit.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness
variable {T γ B : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}
    {v : Levels} {ψ : Config n → ℝ}

theorem terminal_average_of_essential {y : ℝ → ℝ}
    (e : Tendsto y (terminalFilter T) (𝓝 0)) :
    Tendsto (fun s => (∫ t in s..T, y t) / (T-s)) (𝓝[<] T) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,hs,U,hu,eq⟩ := mem_inf_iff.mp
    (show {t | dist (y t) 0 < ε/2} ∈ terminalFilter T from
      Metric.tendsto_nhds.mp e _ (half_pos he))
  obtain ⟨a,ha,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨a,ha,?_⟩
  intro s h
  have ts := h.2
  change dist ((∫ t in s..T, y t) / (T-s)) 0 < ε
  rw [dist_zero_right,norm_div,Real.norm_of_nonneg (sub_pos.mpr ts).le]
  refine lt_of_le_of_lt ((div_le_iff₀ (sub_pos.mpr ts)).mpr ?_) (half_lt_self he)
  rw [← abs_of_pos (sub_pos.mpr ts)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [show ∀ᵐ t, t ∈ U from hu,show ∀ᵐ t, t ≠ T from ae_iff.mpr (by simp)] with t ht ne it
  rw [uIoc_of_le ts.le] at it
  have q : t ∈ {u | dist (y u) 0 < ε/2} :=
    eq.symm ▸ (show t ∈ S ∩ U from ⟨sub ⟨h.1.trans it.1,lt_of_le_of_ne it.2 ne⟩,ht⟩)
  exact (dist_zero_right _).symm.le.trans (le_of_lt q)

theorem LocalLimit.moving_average (e : LocalLimit γ T f a v n)
    (h : Regular f a) (b : bounded f T v)
    (m : Measurable ψ) (r : ∀ x, ‖ψ x‖ ≤ B) :
    IntegrableOn (testPair f v n ψ) (Icc 0 T) ∧
    Tendsto (fun s => (∫ t in s..T, testPair f v n ψ t) / (T-s)) (𝓝[<] T) (𝓝 0) := by
  refine ⟨?_,terminal_average_of_essential (e.moving ψ m B r)⟩
  have i (t) : MemLp ψ 2 (law n (f t).prob) :=
    MemLp.of_bound m.aestronglyMeasurable B (ae_of_all _ r)
  have j : Rows.Square f T (fun _ => ψ) := by
    refine Rows.square_of_bound h (m.comp measurable_snd) (ae_of_all _ i)
      (B := fun _ => B^2) (integrableOn_const measure_Ioc_lt_top.ne) (ae_of_all _ fun t => ?_)
    simpa using integral_mono (i t).integrable_sq (integrable_const (B^2))
      (fun x => by simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (r x) 2)
  obtain ⟨_,u⟩ := b n
  rw [show testPair f v n ψ = Compactness.timePair f (v n) (fun _ => ψ) from rfl,lift_pair]
  exact (pairing u (j.mixed h)).1

end KacLandau.Hierarchy.Bridge
end

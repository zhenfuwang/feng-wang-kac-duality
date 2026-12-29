import KacLandau.HierarchyOriginal

/-! # Restricting the extracted limit to an intermediate time -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}

theorem restrict_cap {u : ℝ × Config n → ℝ} (le : τ ≤ T)
    (h : Cap (times T) volume u B) : Cap (times τ) volume u B := by
  have l : times τ ≤ times T := Measure.restrict_mono_set _ (Icc_subset_Icc_right le)
  exact ⟨h.meas.mono_measure (Measure.prod_mono l le_rfl),ae_mono l h.slices,ae_mono l h.bound⟩

theorem restrict_tests {Φ : Family} (le : τ ≤ T)
    (h : TestsLimit f T Φ σ v) : TestsLimit f τ Φ σ v := by
  intro n g m
  let S := Icc 0 τ
  let G (t : ℝ) := S.indicator g t
  have ms : MeasurableSet S := measurableSet_Icc
  have eq : (times T).restrict S = times τ := by
    rw [times,Measure.restrict_restrict ms,inter_eq_left.mpr (Icc_subset_Icc_right le)]
  change MixedTest (times τ) volume (lift f g) at m
  have test : MixedTest (times T) volume (lift f G) := by
    have e : lift f G = (S ×ˢ Set.univ).indicator (lift f g) := by
      ext ⟨t,x⟩
      by_cases ht : t ∈ S <;> simp [lift,G,indicator,ht]
    rw [e]
    constructor
    · rw [aestronglyMeasurable_indicator_iff (ms.prod MeasurableSet.univ),
        ← Measure.prod_restrict,eq,Measure.restrict_univ]
      exact m.meas
    · have j := m.slices
      rw [← eq,ae_restrict_iff' ms] at j
      filter_upwards [j] with t ht
      by_cases u : t ∈ S
      · simpa [indicator,u] using ht u
      simp [indicator,u]
    · have i := m.norm
      rw [← eq,← IntegrableOn,← integrable_indicator_iff ms] at i
      refine i.congr (ae_of_all _ fun t => ?_)
      by_cases u : t ∈ S <;> simp [mass,indicator,u]
  have y (u : ℝ → Config n → ℝ) :
      (∫ t, Compactness.timePair f u G t ∂times T) =
      ∫ t, Compactness.timePair f u g t ∂times τ := by
    rw [← eq,← integral_indicator ms]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ S <;> simp [Compactness.timePair,G,indicator,ht]
  simpa only [y] using h n G test


end KacLandau.Hierarchy.Bridge
end

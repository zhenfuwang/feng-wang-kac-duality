import KacLandau.SDEJointGrid

/-! # Uniqueness of the full process distribution from conditional increments -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

omit [MeasurableSpace Ω] in
theorem empty_grid (Y : Channel n → ℝ≥0 → Ω → ℝ) :
    (∅ : Finset ℝ≥0).restrict ∘ view Y = fun _ => 0 := by
  ext _ j
  exact False.elim (Finset.notMem_empty _ j.2)

namespace IncrementsLaw

variable (a : IncrementsLaw Y F μ)
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {Z : Channel n → ℝ≥0 → Ω' → ℝ} {G : Filtration ℝ≥0 mΩ'}
include a

theorem grid_eq (b : IncrementsLaw Z G ρ) (I : Finset ℝ≥0) :
    μ.map (I.restrict ∘ view Y) = ρ.map (I.restrict ∘ view Z) := by
  induction I using Finset.induction_on_max with
  | empty =>
    rw [empty_grid Y,empty_grid Z,Measure.map_const,Measure.map_const,measure_univ,measure_univ]
  | insert t I h ih =>
    have e : ∃ s : ℝ≥0, s ≤ t ∧ (∀ r ∈ I, r ≤ s) ∧ (s ∈ I ∨ s = 0) := by
      rcases I.eq_empty_or_nonempty with l|l
      · subst I; exact ⟨0,zero_le,by simp,Or.inr rfl⟩
      exact ⟨I.max' l,(h _ (I.max'_mem l)).le,I.le_max',Or.inl (I.max'_mem l)⟩
    obtain ⟨s,l,u,v⟩ := e
    rw [a.extend I l u v,b.extend I l u v,ih]

theorem law_eq (b : IncrementsLaw Z G ρ) :
    μ.map (view Y) = ρ.map (view Z) := by
  let P (I : Finset ℝ≥0) := μ.map (I.restrict ∘ view Y)
  have u : IsProjectiveLimit (μ.map (view Y)) P :=
    fun I => Measure.map_map (I.measurable_restrict) a.view_meas
  have v : IsProjectiveLimit (ρ.map (view Z)) P := fun I =>
    (Measure.map_map (I.measurable_restrict) b.view_meas).trans (a.grid_eq b I).symm
  exact u.unique v

end IncrementsLaw

end ArrayLaw
end KacLandau.SDE.Driver
end

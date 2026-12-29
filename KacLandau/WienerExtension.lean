import KacLandau.SDEBrownian
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Extending the Gaussian family of Brownian finite-dimensional laws

The time set is uncountable. For each decreasing sequence of cylinders we
approximate its bases from inside by compact sets with summable errors.
A common ultrafilter gives a simultaneous limit on every finite projection
needed in the sequence. This proves the continuity at the empty set required
for extension of the additive cylinder content.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped Topology NNReal ENNReal
namespace KacLandau.Wiener

abbrev Path := ℝ≥0 → ℝ
abbrev content := projectiveFamilyContent isProjectiveMeasureFamily_projectiveFamily

theorem positive_intersection {s : ℕ → Set Path}
    (hs : ∀ m, s m ∈ measurableCylinders (fun _ : ℝ≥0 => ℝ)) (a : Antitone s)
    {ε : ℝ≥0∞} (he : 0 < ε) (b : ∀ m, ε ≤ content (s m)) :
    (⋂ m, s m).Nonempty := by
  classical
  choose I S m e using fun j => (mem_measurableCylinders _).mp (hs j)
  obtain ⟨δ,p,h⟩ := ENNReal.exists_pos_sum_of_countable he.ne' ℕ
  choose K sub k err using fun j => (m j).exists_isCompact_sdiff_lt
    (measure_ne_top (projectiveFamily (I j)) _) (ENNReal.coe_pos.mpr (p j)).ne'
  let bad (j : ℕ) : Set Path := cylinder (α := fun _ => ℝ) (I j) (S j \ K j)
  have y (j : ℕ) : bad j ∈ measurableCylinders (fun _ : ℝ≥0 => ℝ) :=
    cylinder_mem_measurableCylinders _ _ (MeasurableSet.diff (m j) (k j).measurableSet)
  have v (j : ℕ) : content (bad j) ≤ δ j := by
    rw [projectiveFamilyContent_cylinder _ (MeasurableSet.diff (m j) (k j).measurableSet)]
    exact (err j).le
  have z (j : ℕ) : ∃ x ∈ s j, x ∉ accumulate bad j := by
    by_contra! l
    have q : s j ⊆ accumulate bad j := fun x hx => l x hx
    exact h.not_ge <| (b j).trans <| (projectiveFamilyContent_mono _ (hs j)
      (isSetRing_measurableCylinders.accumulate_mem y j) q).trans <|
      (projectiveFamilyContent_iUnion_le _ y j).trans <|
      (Finset.sum_le_sum (fun i _ => v i)).trans (ENNReal.sum_le_tsum _)
  choose x hx no using z
  let X (t : ℝ≥0) := limUnder subnet (fun j => x j t)
  refine ⟨X,mem_iInter.mpr fun j => ?_⟩
  have u : ∀ᶠ i in subnet, (I j).restrict (x i) ∈ K j := by
    filter_upwards [(eventually_ge_atTop j).filter_mono subnet_le] with i hi
    have r := a hi (hx i)
    rw [e j] at r
    by_contra f
    exact no i (mem_accumulate.mpr ⟨j,hi,r,f⟩)
  obtain ⟨y,hy,l⟩ := (k j).ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map fun i => (I j).restrict (x i)) u
  have t : Tendsto (fun i => (I j).restrict (x i)) subnet (𝓝 y) := l
  have r : (I j).restrict X = y := funext fun i => (tendsto_pi_nhds.mp t i).limUnder_eq
  rw [e j]
  exact sub j (r.symm ▸ hy)

theorem content_continuous {s : ℕ → Set Path}
    (hs : ∀ m, s m ∈ measurableCylinders (fun _ : ℝ≥0 => ℝ)) (a : Antitone s)
    (e : (⋂ j, s j) = ∅) : Tendsto (fun j => content (s j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x h => ((not_lt_of_ge bot_le) h).elim,fun ε he => ?_⟩
  have z : ∃ m, content (s m) < ε := by
    by_contra! b
    exact (positive_intersection hs a he b).ne_empty e
  obtain ⟨j,hj⟩ := z
  filter_upwards [eventually_ge_atTop j] with i hi
  exact lt_of_le_of_lt (projectiveFamilyContent_mono _ (hs i) (hs j) (a hi)) hj

theorem sigma : content.IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
  exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders content
    (fun _ _ => projectiveFamilyContent_ne_top _) (fun _ => content_continuous)

/-- The probability law on the product σ-algebra of all paths. -/
def law : Measure Path := content.measure isSetSemiring_measurableCylinders
  generateFrom_measurableCylinders.ge sigma

theorem finite_law : IsProjectiveLimit law projectiveFamily := by
  intro I
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict I) hs,law,AddContent.measure_eq,
    ← cylinder,projectiveFamilyContent_cylinder _ hs]
  · exact generateFrom_measurableCylinders.symm
  exact cylinder_mem_measurableCylinders _ _ hs

instance : IsProbabilityMeasure law := finite_law.isProbabilityMeasure

def coordinate (t : ℝ≥0) (x : Path) := x t

theorem pre_brownian : IsPreBrownianReal coordinate law :=
  ⟨fun I => ⟨(Finset.measurable_restrict I).aemeasurable, finite_law I⟩⟩

end KacLandau.Wiener
end

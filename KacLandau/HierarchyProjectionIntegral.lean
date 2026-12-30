import KacLandau.HierarchyEnergyUniqueness

/-! # Strong space-time convergence on the exhausting positive strips -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
include e

theorem Exhaustive.error_control (sp : Rows.Spatial f T v)
    (cap : Cap (times T) volume (lift f (v n)) A) (j : ℕ) :
    IntegrableOn (D.error l j) (Ioc (D.δ j) T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (D.δ j) T), D.error l j t ≤ A^2 := by
  let F := D.frames l j
  have q := F.projection p.toRegular (e.nonsingular l j)
  have k := (F.ac _ q).continuousOn
  rw [uIcc_of_le (D.lt j).le] at k
  have s := Ioc_subset_Ioc (D.positive j).le (le_refl T)
  have r := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (F.pythagoras _ q sp)
  constructor
  · have i := ((level_integrable cap).mono_set s).integrable.sub
      (k.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    refine i.congr ?_
    filter_upwards [r] with t ht
    exact (eq_sub_of_add_eq ht).symm
  filter_upwards [r,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (s.trans Ioc_subset_Icc_self) cap.bound] with t ht h b
  rw [lift_mass] at b
  rw [F.energy_eq _ q (Ioc_subset_Icc_self h)] at ht
  exact ((le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq ht).trans b

theorem Exhaustive.integrated_error (sp : Rows.Spatial f T v)
    (cap : Cap (times T) volume (lift f (v n)) A) :
    Tendsto (fun j => ∫ t in Ioc (D.δ j) T, D.error l j t) atTop (𝓝 0) := by
  let C (j) := (Ioc (D.δ j) T).indicator (D.error l j)
  have eq (j) : (∫ t in Ioc 0 T, C j t) = ∫ t in Ioc (D.δ j) T, D.error l j t := by
    unfold C
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc (D.positive j).le le_rfl)]
  simp_rw [← eq]
  conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc 0 T))]
  have k := e.error_control l sp cap
  refine tendsto_integral_of_dominated_convergence (fun _ => A^2)
    (fun j => ((k j).1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro j
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp (k j).2)]
      with t ht
    by_cases h : t ∈ Ioc (D.δ j) T
    · rw [show C j t = D.error l j t from indicator_of_mem h _,
        Real.norm_of_nonneg (by exact integral_nonneg fun _ => sq_nonneg _)]
      exact ht h
    simp [C,h,sq_nonneg]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (e.dense l sp cap.slices)] with t ht h
  refine h.congr' ?_
  filter_upwards [D.starts.eventually (gt_mem_nhds ht.1)] with j hj
  exact (indicator_of_mem (show t ∈ Ioc (D.δ j) T from ⟨hj,ht.2⟩) _).symm

end KacLandau.Hierarchy.Bridge
end

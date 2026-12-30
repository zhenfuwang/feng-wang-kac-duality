import KacLandau.HierarchyPhysicalForce
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Jointly measurable versions of weakly measurable Hilbert fields -/

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology RealInnerProductSpace ENNReal
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness

variable {n : ℕ} {T : ℝ}

/-- The squared norm is a countable supremum of affine functionals. -/
theorem measurable_norm (R : ℝ → Bridge.Space n)
    (m : ∀ g : Bridge.Space n, AEStronglyMeasurable (fun t => ⟪R t,g⟫) (times T)) :
    AEStronglyMeasurable (fun t => ‖R t‖) (times T) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let D := denseSeq (Bridge.Space n)
  let v (j : ℕ) (t : ℝ) := 2 * ⟪R t,D j⟫ - ‖D j‖ ^ 2
  have a (j : ℕ) : AEMeasurable (v j) (times T) :=
    (aemeasurable_const.mul (m (D j)).aemeasurable).sub aemeasurable_const
  have e (t : ℝ) : (⨆ j, v j t) = ‖R t‖ ^ 2 := by
    have b (j : ℕ) : v j t ≤ ‖R t‖ ^ 2 := by
      unfold v
      linarith [norm_sub_sq_real (R t) (D j), sq_nonneg ‖R t - D j‖]
    refine le_antisymm (ciSup_le b) (le_of_forall_pos_lt_add fun ε he => ?_)
    obtain ⟨j,hj⟩ := (denseRange_denseSeq (Bridge.Space n)).exists_dist_lt (R t)
      (Real.sqrt_pos.mpr he)
    change dist (R t) (D j) < √ε at hj
    rw [dist_eq_norm] at hj
    have y : ‖R t - D j‖ ^ 2 < ε := by
      simpa only [Real.sq_sqrt he.le] using pow_lt_pow_left₀ hj (norm_nonneg _) (by decide : 2 ≠ 0)
    have c : v j t ≤ ⨆ i, v i t :=
      le_ciSup (f := fun i => v i t) ⟨_,forall_mem_range.mpr b⟩ j
    refine lt_of_lt_of_le ?_ (add_le_add_left c ε)
    unfold v
    linarith [norm_sub_sq_real (R t) (D j)]
  refine (AEMeasurable.iSup a).sqrt.aestronglyMeasurable.congr (ae_of_all _ fun t => ?_)
  exact (congrArg Real.sqrt (e t)).trans (Real.sqrt_sq (norm_nonneg _))


/-- Choose a measurable index in a countable dense set. Outside the common
full-measure set of correct distance representatives any index is allowed. -/
private theorem measurable_selection (R : ℝ → Bridge.Space n)
    (m : ∀ g : Bridge.Space n, AEStronglyMeasurable (fun t => ⟪R t,g⟫) (times T))
    (D : ℕ → Bridge.Space n) (dense : DenseRange D) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℝ → ℕ, Measurable j ∧ ∀ᵐ t ∂times T, dist (R t) (D (j t)) < ε := by
  classical
  have d (i : ℕ) : AEMeasurable (fun t => dist (R t) (D i)) (times T) := by
    have a := (measurable_norm R m).aemeasurable
    have r : AEMeasurable (fun t => ‖R t‖ ^ 2 - 2 * ⟪R t,D i⟫ + ‖D i‖ ^ 2) (times T) :=
      ((a.pow_const 2).sub (aemeasurable_const.mul (m (D i)).aemeasurable)).add aemeasurable_const
    refine r.sqrt.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [dist_eq_norm, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
  let u (i : ℕ) := (d i).mk _
  let S := ⋃ i, {t | u i t < ε}
  have a (i) : MeasurableSet {t | u i t < ε} :=
    measurableSet_lt (d i).measurable_mk measurable_const
  let p (t : ℝ) (i : ℕ) := u i t < ε ∨ t ∉ S
  have ex (t) : ∃ i, p t i := by
    by_cases h : t ∈ S
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    exact ⟨0,Or.inr h⟩
  refine ⟨fun t => Nat.find (ex t),measurable_find ex
    (fun i => (a i).union (MeasurableSet.iUnion a).compl),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (d i).ae_eq_mk)] with t ht
  obtain ⟨j,hj⟩ := dense.exists_dist_lt (R t) he
  have ok : t ∈ S := mem_iUnion.mpr ⟨j, (ht j).symm.trans_lt hj⟩
  exact (ht _).trans_lt ((Nat.find_spec (ex t)).resolve_right (not_not.mpr ok))


/-- Summable Hilbert errors give convergence for almost every spatial point. -/
private theorem summable_slices {V : ℕ → Bridge.Space n} {W : Bridge.Space n}
    (h : Summable (fun j => dist W (V j))) :
    ∀ᵐ x ∂volume, Tendsto (fun j => V j x) atTop (𝓝 (W x)) := by
  have b : ∑' j, ‖W - V j‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa only [dist_eq_norm] using h)
  have a := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun j => Lp.aestronglyMeasurable (W - V j)) (by simpa only [Lp.enorm_def] using b)
  filter_upwards [a,ae_all_iff.mpr fun j => Lp.coeFn_sub W (V j)] with x hx ex
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  convert hx.tendsto_atTop_zero using 1
  funext j
  rw [dist_comm,dist_eq_norm,ex j]
  rfl

/-- A weakly measurable family of spatial L² classes has a jointly measurable
representative. No integrability in the time variable is needed here. -/
theorem realize (R : ℝ → Bridge.Space n)
    (m : ∀ g : Bridge.Space n, AEStronglyMeasurable (fun t => ⟪R t,g⟫) (times T)) :
    ∃ G : ℝ × Config n → ℝ, Measurable G ∧
      ∀ᵐ t ∂times T, (fun x => G (t,x)) =ᵐ[volume] (R t : Config n → ℝ) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let D := denseSeq (Bridge.Space n)
  choose j mj aj using fun k : ℕ =>
    measurable_selection R m D (denseRange_denseSeq _) (ε := (1/2 : ℝ)^k) (by positivity)
  let G (k : ℕ) (z : ℝ × Config n) := D (j k z.1) z.2
  have d : Measurable (fun z : ℕ × Config n => D z.1 z.2) :=
    measurable_from_prod_countable_right fun i => (Lp.stronglyMeasurable (D i)).measurable
  have mg (k) : Measurable (G k) :=
    d.comp (((mj k).comp measurable_fst).prodMk measurable_snd)
  refine ⟨_,Measurable.liminf mg,?_⟩
  filter_upwards [ae_all_iff.mpr aj] with t ht
  have s : Summable (fun k => dist (R t) (D (j k t))) :=
    Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun k => (ht k).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [summable_slices (V := fun k => D (j k t)) s] with x hx
  exact hx.liminf_eq

end KacLandau.Hierarchy.Exchange.Physical
end

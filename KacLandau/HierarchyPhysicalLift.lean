import KacLandau.HierarchyChargeZero

/-!
# Removing the moving tensor weight on positive time strips

The tensor density has a positive minimum on every compact cylinder away
from time zero. Removing one measurable null set of times ensures local
integrability of every spatial slice, simultaneously on all compact sets.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll

private theorem tensor_min {n : ℕ} {s T : ℝ} {f : Curve} {a : ScalarField}
    (p : Positive f a) (hs : 0 < s) {K : Set (Config n)} (k : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc s T, ∀ x ∈ K, c ≤ √((f t).tensor n x) := by
  let J := Icc s T ×ˢ K
  have d : ContinuousOn (fun y : ℝ × Config n => (f y.1).tensor n y.2) J :=
    fun y hy => (Trace.tensor_joint p.toRegular (hs.trans_le hy.1.1) y.2).continuousWithinAt
  by_cases j : J.Nonempty
  · obtain ⟨y,hy,b⟩ := (isCompact_Icc.prod k).exists_isMinOn j d
    exact ⟨_,Real.sqrt_pos.mpr (p.tensor (hs.trans_le hy.1.1) y.2),
      fun t ht x hx => Real.sqrt_le_sqrt (b (show (t,x) ∈ J from ⟨ht,hx⟩))⟩
  exact ⟨1,one_pos,fun t ht x hx => (j ⟨(t,x),ht,hx⟩).elim⟩

theorem localize_weight {n : ℕ} {u : ℝ → Config n → ℝ} {s T : ℝ} {f : Curve} {a : ScalarField}
    (p : Positive f a) (hs : 0 < s) (m : Rows.Joint u)
    (l : MemLp (lift f u) 2 (space n T)) {η : ℝ → ℝ} (me : Measurable η)
    {B : ℝ} (b : ∀ t, ‖η t‖ ≤ B) (z : ∀ t, t ≤ s → η t = 0) :
    ∃ U : ℝ → Config n → ℝ, LocalField T U ∧
      (∀ᵐ t ∂times T, ∀ x, U t x = η t * u t x) ∧
      (∀ t, η t = 0 → ∀ x, U t x = 0) := by
  obtain ⟨N,r,q,e⟩ := exists_measurable_superset_of_null (ae_iff.mp (slices_l2 l))
  let J := Ioc s T ∩ Nᶜ
  let U := fun (t : ℝ) (x : Config n) => J.indicator η t * u (posTime t) x
  have j : MeasurableSet J := measurableSet_Ioc.inter q.compl
  have g : Measurable (Function.uncurry U) := ((me.indicator j).comp measurable_fst).mul m
  have off (t : ℝ) (ht : t ∉ J) (x : Config n) : U t x = 0 := by
    simp only [U,indicator_of_notMem ht,zero_mul]
  have onJ (t : ℝ) (ht : t ∈ J) (x : Config n) : U t x = η t * u t x := by
    simp only [U,indicator_of_mem ht,posTime_eq (hs.trans ht.1.1)]
  have bp : 0 ≤ B := (norm_nonneg _).trans (b 0)
  have major (K : Set (Config n)) (k : IsCompact K) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ x ∈ K, ‖U t x‖ ≤ C * ‖lift f u (t,x)‖ := by
    obtain ⟨c,cp,d⟩ := tensor_min (T := T) p hs k
    refine ⟨B / c,by positivity,fun t x hx => ?_⟩
    by_cases ht : t ∈ J
    · rw [onJ t ht,lift,norm_mul,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((b t).trans ?_) (norm_nonneg _)
      exact (div_mul_cancel₀ B cp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (d t (Ioc_subset_Icc_self ht.1) x hx) (by positivity))
    rw [off _ ht,norm_zero]
    positivity
  have slices (t : ℝ) : LocallyIntegrable (U t) volume := by
    by_cases ht : t ∈ J
    swap
    · rw [show U t = fun _ => 0 from funext (off t ht)]
      exact (integrable_zero _ _ _).locallyIntegrable
    have h : MemLp (fun x => lift f u (t,x)) 2 volume :=
      Classical.byContradiction fun w => ht.2 (r w)
    have y : Measurable (U t) := g.comp (measurable_const.prodMk measurable_id)
    refine locallyIntegrable_iff.mpr fun K k => ?_
    obtain ⟨C,_,d⟩ := major K k
    have i := (h.locallyIntegrable (by norm_num)).integrableOn_isCompact k
    exact (i.norm.const_mul C).mono' y.aestronglyMeasurable
      ((ae_restrict_mem k.measurableSet).mono (d t))
  refine ⟨U,LocalField.of_restrict g slices ?_,?_,?_⟩
  · intro K k
    obtain ⟨C,cp,d⟩ := major K k
    refine ((l.restrict (Prod.snd ⁻¹' K)).const_smul C).mono g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (k.measurableSet.preimage measurable_snd)] with y hy
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg cp]
    exact d _ _ hy
  · have good : ∀ᵐ t ∂times T, t ∉ N := ae_iff.mpr (by simpa using e)
    filter_upwards [good,ae_restrict_mem measurableSet_Icc] with t h ht
    rcases le_or_gt t s with u'|u'
    · intro x
      rw [off t (fun w => u'.not_gt w.1.1),z t u',zero_mul]
    exact onJ t ⟨⟨u',ht.2⟩,h⟩
  · intro t h x
    by_cases ht : t ∈ J
    · rw [onJ t ht,h,zero_mul]
    exact off t ht x

end KacLandau.Hierarchy.Exchange.Physical
end

import KacLandau.SDEMeshCompact

/-! # Removing energy cutoffs without a moment assumption -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


open MaxwellMolecules Approx
variable {C : ℝ} {W : Channel n → ℝ≥0 → Source n Ω → ℝ}

theorem energy_tail (X : ℝ≥0 → Ω → Config n) (m : ∀ t, StronglyMeasurable (X t)) :
    Tendsto (fun k : ℕ => source n μ {q | (k:ℝ) < energy (X 0 q.1)}) atTop (𝓝 0) := by
  let D := fun k : ℕ => {q : Source n Ω | (k:ℝ) < energy (X 0 q.1)}
  have d (k) : NullMeasurableSet (D k) (source n μ) :=
    (measurableSet_lt measurable_const
      (energy_cont.measurable.comp ((m 0).measurable.comp measurable_fst))).nullMeasurableSet
  have a : Antitone D := by
    intro i j l q b
    exact lt_of_le_of_lt (show (i:ℝ) ≤ (j:ℝ) from Nat.cast_le.mpr l) b
  have z : (⋂ k, D k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q b => ?_
    obtain ⟨k,l⟩ := exists_nat_gt (energy (X 0 q.1))
    exact l.not_ge (le_of_lt (mem_iInter.mp b k))
  have y := tendsto_measure_iInter_atTop d a ⟨0,measure_ne_top _ _⟩
  rw [z,measure_empty] at y
  exact y

omit [IsProbabilityMeasure μ] in
theorem local_limit {P : Measure Ω} {D : ℕ → Set Ω} {Z : ℕ → Ω → ℝ} {U : Ω → ℝ}
    (tail : Tendsto (fun k => P (D k)) atTop (𝓝 0))
    (h : ∀ k, ∃ (z : ℕ → Ω → ℝ) (u : Ω → ℝ), TendstoInMeasure P z atTop u ∧
      ∀ j q, q ∉ D k → z j q = Z j q ∧ u q = U q) : TendstoInMeasure P Z atTop U := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun u hu => .of_forall fun _ => hu.trans_le bot_le,fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := (tail.eventually (gt_mem_nhds hb)).exists
  obtain ⟨z,u,y,d⟩ := h k
  have r : P (D k) + 0 < b := by rw [add_zero]; exact hk
  filter_upwards [(tendsto_const_nhds.add (y ε hε)).eventually (gt_mem_nhds r)] with j hj
  refine lt_of_le_of_lt (le_trans ?_ (measure_union_le (D k) _)) hj
  apply measure_mono
  intro q hq
  by_cases l : q ∈ D k
  · exact Or.inl l
  right
  change ε ≤ edist (z j q) (u q)
  rw [(d j q l).1,(d j q l).2]
  exact hq

/-- The shell cutoff is constant along the constructed solution. Its
complementary event controls all mesh sizes at once. -/
theorem unrestricted_limit (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (d : ContDiff ℝ 2 f) (t : ℝ≥0) :
    TendstoInMeasure (source n μ) (stochasticSum γ (liftPath X) W f t) atTop
      (compensated γ (liftPath X) f t) := by
  refine local_limit (energy_tail (μ := μ) X m) (fun k => ?_)
  refine ⟨_,_,(L.compact_limit I H lo hi e ((shellCut_smooth k).mul d)
    (shellCut_support k).mul_right t).1,?_⟩
  intro j q l
  have u (s) (_ : s ∈ Icc (0:ℝ) t) : shellCut k (liftPath X s q) = 1 := by
    rw [liftPath,shell_along p]
    apply (shellBump k).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    exact (not_lt.mp l).trans (le_add_of_nonneg_right zero_le_one)
  exact sums_localize d ⟨t.coe_nonneg,le_rfl⟩ γ W k j q u

theorem particle_limit (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (i : Fin n) (a : Axis) (t : ℝ≥0) :
    TendstoInMeasure (source n μ) (particleSum γ (liftPath X) W i a t) atTop
      (fun q => X t q.1 i a - X 0 q.1 i a -
        ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
          (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a) := by
  rw [particleSum_eq]
  unfold liftPath
  have y := L.unrestricted_limit I H lo hi e p (coord (i,a)).contDiff t
  unfold compensated liftPath at y
  simpa only [coord_apply,coordinate_generator,Real.toNNReal_coe,Real.toNNReal_zero] using y

end WienerIntegral
end KacLandau.SDE.Driver
end

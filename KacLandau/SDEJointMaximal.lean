import KacLandau.SDEDriverSystemOrdered

/-! # A maximal estimate for continuous martingales with given terminal value -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Y : ℝ≥0 → Ω → ℝ} {z : Lp ℝ 2 μ}

/-- Versions are allowed to be continuous outside a common null set. -/
structure Represents (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (Y : ℝ≥0 → Ω → ℝ)
    (z : Lp ℝ 2 μ) : Prop where
  adapted : ∀ t, Measurable[F t] (Y t)
  cont : ∀ᵐ q ∂μ, Continuous (fun t => Y t q)
  integrable : ∀ t, Integrable (Y t) μ
  terminal : ∀ t {B : Set Ω}, MeasurableSet[F t] B → (∫ q in B, Y t q ∂μ) = ∫ q in B, z q ∂μ

omit [IsProbabilityMeasure μ] in
theorem norm_cut {B : Set Ω} (b : MeasurableSet B) (x : Lp ℝ 2 μ) :
    ‖cut b x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae b x] with q e
  by_cases h : q ∈ B <;> simp [e,h]

theorem set_bound {B : Set Ω} (b : MeasurableSet B) (x : Lp ℝ 2 μ) :
    (∫ q in B, x q ∂μ) ≤ ‖x‖ := by
  rw [← integral_indicator b,← integral_congr_ae (cut_ae b x),← inner_one]
  refine (real_inner_le_norm _ _).trans ?_
  have a := Lp.norm_const_le 2 μ (1:ℝ)
  simp at a
  simpa using mul_le_mul a (norm_cut b x) (norm_nonneg _) zero_le_one

theorem Represents.fin (h : Represents F Y z) (d : ℝ) (S : Finset ℝ≥0) :
    d * μ.real (⋃ t ∈ S, {q | d ≤ Y t q}) ≤ ∫ q in ⋃ t ∈ S, {q | d ≤ Y t q}, z q ∂μ := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    let B := ⋃ t ∈ S, {q | d ≤ Y t q}
    let C := {q | d ≤ Y a q} \ B
    have b : MeasurableSet[F a] B := S.measurableSet_biUnion fun t ht =>
      measurableSet_le measurable_const ((h.adapted t).le (F.mono (ha t ht).le))
    have c : MeasurableSet[F a] C :=
      (measurableSet_le measurable_const (h.adapted a)).diff b
    have g := F.le a _ c
    have p : Disjoint B C := disjoint_sdiff_self_right
    have eq : (⋃ t ∈ insert a S, {q | d ≤ Y t q}) = B ∪ C := by
      ext q
      simp only [Finset.set_biUnion_insert,mem_union,C,Set.mem_sdiff,B]
      tauto
    have i := (Lp.memLp z).integrable (by norm_num)
    rw [eq,measureReal_union p g (measure_ne_top μ _) (measure_ne_top μ _),mul_add,setIntegral_union p g i.integrableOn i.integrableOn,
      ← h.terminal a c]
    exact add_le_add ih (setIntegral_ge_of_const_le_real g (measure_ne_top _ _)
      (fun _ hq => hq.1) (h.integrable a).integrableOn)

theorem Represents.maximal (h : Represents F Y z) {d : ℝ} (hd : 0 < d) :
    μ (⋃ k, {q | d ≤ Y (TopologicalSpace.denseSeq ℝ≥0 k) q}) ≤
    ENNReal.ofReal (‖z‖ / d) := by
  let D := TopologicalSpace.denseSeq ℝ≥0
  rw [measure_iUnion_eq_iSup_accumulate]
  apply iSup_le
  intro i
  let S := (Finset.range (i+1)).image D
  let B := ⋃ t ∈ S, {q | d ≤ Y t q}
  have b : MeasurableSet B := S.measurableSet_biUnion fun t _ =>
    measurableSet_le measurable_const ((h.adapted t).le (F.le t))
  refine (measure_mono (t := B) ?_).trans ?_
  · intro q hq
    obtain ⟨k,hq⟩ := mem_iUnion.mp hq
    obtain ⟨l,hq⟩ := mem_iUnion.mp hq
    exact mem_iUnion₂.mpr ⟨D k,Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩,hq⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
    le_div_iff₀ hd,mul_comm]
  exact (h.fin d S).trans (set_bound b z)

end Terminal
end KacLandau.SDE.Driver
end

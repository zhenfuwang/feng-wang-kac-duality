import KacLandau.Density
import Mathlib.Analysis.Real.Sqrt

/-! # Quadratic transport via the common part of two probability laws -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KacLandau

variable {X : Type*} [MeasurableSpace X]

/-- The two marginal conditions for a coupling. -/
structure Couples (π : Measure (X × X)) (μ ν : Measure X) : Prop where
  fst : MeasurePreserving Prod.fst π μ
  snd : MeasurePreserving Prod.snd π ν

/-- For the squared Euclidean cost this gives the usual 2-Wasserstein distance.
The integrability constraint excludes infinite costs, which cannot improve a
finite infimum. Below we construct an admissible coupling in each application. -/
def transport (c : X × X → ℝ) (μ ν : Measure X) :=
  √(sInf {v : ℝ | ∃ π : Measure (X × X), Couples π μ ν ∧ Integrable c π ∧
    v = ∫ z, c z ∂π})

namespace Couples
variable {π : Measure (X × X)} {μ ν : Measure X}

theorem bound {c : X × X → ℝ} (h : Couples π μ ν) (hc : Integrable c π)
    (hn : ∀ z, 0 ≤ c z) : transport c μ ν ≤ √(∫ z, c z ∂π) := by
  apply Real.sqrt_le_sqrt
  refine csInf_le ⟨0,?_⟩ ⟨π,h,hc,rfl⟩
  rintro v ⟨q,_,_,rfl⟩
  exact integral_nonneg hn

theorem same (μ : Measure X) :
    Couples (μ.map (fun x => (x,x))) μ μ := by
  constructor
  · exact ⟨measurable_fst, (Measure.map_map measurable_fst
      (measurable_id.prodMk measurable_id)).trans Measure.map_id⟩
  · exact ⟨measurable_snd, (Measure.map_map measurable_snd
      (measurable_id.prodMk measurable_id)).trans Measure.map_id⟩

theorem add {π' : Measure (X × X)} {μ' ν' : Measure X} (h : Couples π μ ν)
    (k : Couples π' μ' ν') : Couples (π + π') (μ + μ') (ν + ν') := by
  constructor
  · exact ⟨measurable_fst,by rw [Measure.map_add _ _ measurable_fst,h.fst.map_eq,k.fst.map_eq]⟩
  · exact ⟨measurable_snd,by rw [Measure.map_add _ _ measurable_snd,h.snd.map_eq,k.snd.map_eq]⟩

/-- Couple subprobabilities of equal mass independently. -/
theorem exists_of_mass (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) : ∃ π, Couples π μ ν := by
  by_cases z : μ univ = 0
  · have a := Measure.measure_univ_eq_zero.mp z
    have b := Measure.measure_univ_eq_zero.mp (h.symm.trans z)
    rw [a,b]
    exact ⟨_,same _⟩
  refine ⟨(μ univ)⁻¹ • μ.prod ν,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,← h,
      smul_smul, ENNReal.inv_mul_cancel z (measure_ne_top _ _),one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,
      smul_smul, ENNReal.inv_mul_cancel z (measure_ne_top _ _),one_smul]

theorem finite_cost (h : Couples π μ ν) {c : X × X → ℝ} {W : X → ℝ}
    (hc : Measurable c) (h₀ : ∀ z, 0 ≤ c z)
    (hW : ∀ z, c z ≤ 2 * (W z.1 + W z.2))
    (u : Integrable W μ) (v : Integrable W ν) :
    Integrable c π ∧ ∫ z, c z ∂π ≤ 2 * ((∫ x, W x ∂μ) + ∫ y, W y ∂ν) := by
  have a : Integrable (fun z => W z.1) π := h.fst.integrable_comp_of_integrable u
  have b : Integrable (fun z => W z.2) π := h.snd.integrable_comp_of_integrable v
  have d := (a.add b).const_mul 2
  have i : Integrable c π :=
    d.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => (Real.norm_of_nonneg (h₀ z)).trans_le (hW z))
  refine ⟨i,(integral_mono i d hW).trans_eq ?_⟩
  rw [integral_const_mul,integral_add' a b,mp_int h.fst u,mp_int h.snd v]

end Couples

theorem transport_overlap {μ ν m u v : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (l : m + u = μ) (r : m + v = ν)
    {c : X × X → ℝ} {W : X → ℝ} (hc : Measurable c) (h₀ : ∀ z, 0 ≤ c z)
    (hd : ∀ x, c (x,x) = 0) (hW : ∀ z, c z ≤ 2 * (W z.1 + W z.2))
    (hi : Integrable W μ) (hj : Integrable W ν)
    (eq : ∫ x, W x ∂μ = ∫ x, W x ∂ν) :
    transport c μ ν ≤ √(4 * ∫ x, W x ∂v) := by
  have hm : m ≤ μ := (Measure.le_add_right (ν' := u) le_rfl).trans_eq l
  have hu : u ≤ μ := (Measure.le_add_left (ν' := m) le_rfl).trans_eq l
  have hv : v ≤ ν := (Measure.le_add_left (ν' := m) le_rfl).trans_eq r
  have := isFiniteMeasure_of_le μ hm
  have := isFiniteMeasure_of_le μ hu
  have := isFiniteMeasure_of_le ν hv
  have z : u univ = v univ := by
    apply (ENNReal.add_right_inj (measure_ne_top m univ)).mp
    rw [← Measure.add_apply,← Measure.add_apply,l,r,measure_univ,measure_univ]
  obtain ⟨π,h⟩ := Couples.exists_of_mass u v z
  obtain ⟨i,b⟩ := h.finite_cost hc h₀ hW (hi.mono_measure hu) (hj.mono_measure hv)
  have dm : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
  have hdiag := Couples.same m
  have d : Integrable c (m.map (fun x => (x,x))) := by
    rw [integrable_map_measure hc.aestronglyMeasurable dm.aemeasurable]
    simp only [Function.comp_def,hd]
    exact integrable_zero X ℝ m
  have cp := hdiag.add h
  rw [l,r] at cp
  apply (cp.bound (integrable_add_measure.mpr ⟨d,i⟩) h₀).trans
  apply Real.sqrt_le_sqrt
  rw [integral_add_measure d i,integral_map dm.aemeasurable
    hc.aestronglyMeasurable]
  simp only [hd,integral_zero,zero_add]
  rw [← l,← r,integral_add_measure (hi.mono_measure hm) (hi.mono_measure hu),
    integral_add_measure (hi.mono_measure hm) (hj.mono_measure hv)] at eq
  linarith

end KacLandau
end

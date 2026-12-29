import KacLandau.SDEDriverIsometry
noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE

open Approx
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {γ : ℝ} {f h : Config n → ℝ}
  {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}

def row (γ : ℝ) (f : Config n → ℝ) (x : Config n) : EuclideanSpace ℝ (Channel n) :=
  WithLp.toLp 2 (fun c => integrand γ f c x)

theorem row_meas (γ : ℝ) (d : ContDiff ℝ 2 f) : Measurable (row γ f) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (integrand_measurable γ d))

theorem inner_row (γ : ℝ) (f h : Config n → ℝ) (x : Config n) :
    ⟪row γ f x, row γ h x⟫ = bracketDensity γ f h x := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [row,mul_comm]

/-- A predictable elementary integrand, tested against a smooth compact observable. -/
structure Elementary (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ) where
  s : ℝ≥0
  t : ℝ≥0
  st : s ≤ t
  B : Set Ω
  before : MeasurableSet[ℱ s] B
  f : Config n → ℝ
  smooth : ContDiff ℝ 2 f
  support : HasCompactSupport f

namespace Elementary
variable (a : Elementary n ℱ)
def cell := Ioc (a.s:ℝ) a.t ×ˢ a.B
theorem meas : MeasurableSet a.B := ℱ.le a.s _ a.before
theorem cell_meas : MeasurableSet a.cell := measurableSet_Ioc.prod a.meas
def gain (γ : ℝ) (X : ℝ≥0 → Ω → Config n) :=
  a.B.indicator (observableMartingale γ X a.f a.t - observableMartingale γ X a.f a.s)
def exposure (γ : ℝ) (X : ℝ≥0 → Ω → Config n) :=
  a.cell.indicator (fun r : ℝ × Ω => row γ a.f (X r.1.toNNReal r.2))
end Elementary

namespace MartingaleSystem
variable (A : MartingaleSystem γ X m μ) (a b : Elementary n (Filtration.natural X m))
include A

theorem gain_mem : MemLp (a.gain γ X) 2 μ :=
  (((A.memLp_two a.smooth a.support a.t).sub
    (A.memLp_two a.smooth a.support a.s))).indicator a.meas

theorem exposure_mem : MemLp (a.exposure γ X) 2 (volume.prod μ) := by
  rw [Elementary.exposure,memLp_indicator_iff_restrict a.cell_meas]
  refine (memLp_two_iff_integrable_sq_norm
    ((row_meas γ a.smooth).comp A.joint).aestronglyMeasurable).mpr ?_
  simp only [Function.comp_apply,← real_inner_self_eq_norm_sq,inner_row]
  rw [Elementary.cell,← Measure.prod_restrict]
  exact (A.bracket_int a.smooth a.support a.smooth a.support a.t).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_left a.s.coe_nonneg))
      (Measure.restrict_le_self))

abbrev NoiseSpace (n : ℕ) (μ : Measure Ω) :=
  Lp (EuclideanSpace ℝ (Channel n)) 2 ((volume : Measure ℝ).prod μ)
def source : NoiseSpace n μ := (A.exposure_mem a).toLp _
def target : Lp ℝ 2 μ := (A.gain_mem a).toLp _

theorem inner_target : ⟪A.target a, A.target b⟫ =
    ∫ q in a.B ∩ b.B, (observableMartingale γ X a.f a.t q -
      observableMartingale γ X a.f a.s q) * (observableMartingale γ X b.f b.t q -
      observableMartingale γ X b.f b.s q) ∂μ := by
  rw [L2.inner_def,← integral_indicator (a.meas.inter b.meas)]
  apply integral_congr_ae
  filter_upwards [(A.gain_mem a).coeFn_toLp,(A.gain_mem b).coeFn_toLp] with q ea eb
  rw [target,target,ea,eb,Elementary.gain,Elementary.gain,Real.inner_apply]
  by_cases u : q ∈ a.B <;> by_cases v : q ∈ b.B <;> simp [u,v,mul_comm]

theorem inner_source : ⟪A.source a, A.source b⟫ =
    ∫ q in a.B ∩ b.B, (∫ r in Ioc (max (a.s:ℝ) (b.s:ℝ)) (min (a.t:ℝ) (b.t:ℝ)),
      bracketDensity γ a.f b.f (X r.toNNReal q)) ∂μ := by
  let s := Ioc (max (a.s:ℝ) (b.s:ℝ)) (min (a.t:ℝ) (b.t:ℝ))
  let B := a.B ∩ b.B
  have e : a.cell ∩ b.cell = s ×ˢ B := by rw [Elementary.cell,Elementary.cell,
    prod_inter_prod,Set.Ioc_inter_Ioc]
  let F (z : ℝ × Ω) := bracketDensity γ a.f b.f (X z.1.toNNReal z.2)
  have k : Integrable F ((volume.restrict s).prod (μ.restrict B)) :=
    (A.bracket_int a.smooth a.support b.smooth b.support a.t).mono_measure
      (Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc
        (a.s.coe_nonneg.trans (le_max_left _ _)) (min_le_left _ _))) Measure.restrict_le_self)
  refine Eq.trans ?_ (integral_prod_symm F k)
  rw [L2.inner_def,Measure.prod_restrict,← e,← integral_indicator (a.cell_meas.inter b.cell_meas)]
  apply integral_congr_ae
  filter_upwards [(A.exposure_mem a).coeFn_toLp,(A.exposure_mem b).coeFn_toLp] with q ea eb
  rw [source,source,ea,eb,Elementary.exposure,Elementary.exposure]
  by_cases u : q ∈ a.cell <;> by_cases v : q ∈ b.cell <;> simp [u,v,inner_row,F]

theorem gram_ordered (p : a.s ≤ b.s) : ⟪A.source a, A.source b⟫ = ⟪A.target a, A.target b⟫ := by
  have r := A.mart a.smooth a.support
  have d := A.mart b.smooth b.support
  have i := A.memLp_two a.smooth a.support
  have j := A.memLp_two b.smooth b.support
  let ℱ := Filtration.natural X m
  have h : MeasurableSet[ℱ b.s] (a.B ∩ b.B) := (ℱ.mono p _ a.before).inter b.before
  rw [A.inner_source,A.inner_target,max_eq_right (show (a.s:ℝ) ≤ b.s from p)]
  rcases le_total b.s a.t with l|l
  · rw [Driver.align r i d j p l b.st h,
      A.conditional_isometry a.smooth a.support b.smooth b.support (le_min l b.st) h]
    rfl
  · rw [Set.Ioc_eq_empty_of_le ((min_le_left _ _).trans (show (a.t:ℝ) ≤ b.s from l))]
    have z := Driver.pull_diff d j b.st h
      (((r.stronglyAdapted a.t).mono (ℱ.mono l)).sub
        ((r.stronglyAdapted a.s).mono (ℱ.mono p))) ((i a.t).sub (i a.s)) b.s
    simpa using z.symm

theorem gram : ⟪A.source a, A.source b⟫ = ⟪A.target a, A.target b⟫ := by
  rcases le_total a.s b.s with p|p
  · exact A.gram_ordered a b p
  · rw [real_inner_comm, A.gram_ordered b a p,real_inner_comm]

end MartingaleSystem
end KacLandau.SDE
end

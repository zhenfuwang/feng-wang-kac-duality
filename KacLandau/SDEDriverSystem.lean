import KacLandau.SDEDriverBracket

/-! # From the martingale problem to square integrable martingales -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE

open Approx Driver

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n : ℕ} {γ : ℝ} {f h : Config n → ℝ} {X : ℝ≥0 → Ω → Config n}
  {m : ∀ t, StronglyMeasurable (X t)}

def along (X : ℝ≥0 → Ω → Config n) (f : Config n → ℝ) (q : Ω) (u : ℝ) :=
  f (X u.toNNReal q)

def bracket (γ : ℝ) (X : ℝ≥0 → Ω → Config n) (f h : Config n → ℝ)
    (t : ℝ≥0) (q : Ω) := prim (along X (bracketDensity γ f h) q) t

def productProcess (γ : ℝ) (X : ℝ≥0 → Ω → Config n) (f h : Config n → ℝ)
    (t : ℝ≥0) (q : Ω) :=
  observableMartingale γ X f t q * observableMartingale γ X h t q - bracket γ X f h t q

/-- A continuous solution of the martingale problem with locally integrable drifts. -/
structure MartingaleSystem (γ : ℝ) (X : ℝ≥0 → Ω → Config n)
    (m : ∀ t, StronglyMeasurable (X t)) (μ : Measure Ω) : Prop where
  cont : ∀ q, Continuous (fun t => X t q)
  drift : ∀ {f : Config n → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f → ∀ t : ℝ≥0,
    Integrable (fun r : ℝ × Ω => along X (generator γ n f) r.2 r.1)
      ((volume.restrict (Ioc 0 (t:ℝ))).prod μ)
  mart : ∀ {f : Config n → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f →
    Martingale (observableMartingale γ X f) (Filtration.natural X m) μ

omit [IsFiniteMeasure μ] in
theorem transfer_martingale {ℱ : Filtration ℝ≥0 mΩ} {U V : ℝ≥0 → Ω → ℝ}
    (u : Martingale U ℱ μ) (v : StronglyAdapted ℱ V)
    (e : ∀ t, V t =ᵐ[μ] U t) : Martingale V ℱ μ := by
  refine ⟨v,fun s t l => ?_⟩
  exact (condExp_congr_ae (e t)).trans ((u.condExp_ae_eq l).trans (e s).symm)

namespace MartingaleSystem
variable (A : MartingaleSystem γ X m μ)
include A

omit [IsFiniteMeasure μ] in
theorem joint : Measurable (fun r : ℝ × Ω => X r.1.toNNReal r.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun u : ℝ => X u.toNNReal)
    (fun q => (A.cont q).comp continuous_real_toNNReal) (fun _ => (m _).measurable)

omit [IsFiniteMeasure μ] in
theorem adapted_primitive (d : Measurable f) (t : ℝ≥0) :
    StronglyMeasurable[Filtration.natural X m t] (fun q => prim (along X f q) t) := by
  let ℱ := Filtration.natural X m
  let Y (u : ℝ) (q : Ω) := X (min u.toNNReal t) q
  have y (u) : Measurable[ℱ t] (Y u) :=
    ((Filtration.stronglyAdapted_natural m (min u.toNNReal t)).mono
      (ℱ.mono (min_le_right _ _))).measurable
  have g (q) : Continuous (fun u => Y u q) :=
    (A.cont q).comp (continuous_real_toNNReal.min continuous_const)
  have z := measurable_uncurry_of_continuous_of_measurable (u := Y) g y
  let _ : MeasurableSpace Ω := ℱ t
  have k := (d.comp z).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) t))
  convert k using 1
  funext q
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have l : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
  change f (X u.toNNReal q) = f (Y u q)
  simp only [Y,min_eq_left l]

omit [IsFiniteMeasure μ] in
theorem data (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) :
    ∃ C, Data μ (Filtration.natural X m) (along X f) (along X (generator γ n f)) C := by
  obtain ⟨C,k⟩ := j.exists_bound_of_continuous d.continuous
  refine ⟨|C|,abs_nonneg _,fun q u => ?_,fun q => ?_,fun t => ?_,
    d.continuous.measurable.comp A.joint,A.drift d j,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (k _).trans (le_abs_self _)
  · exact d.continuous.comp ((A.cont q).comp continuous_real_toNNReal)
  · simp only [along,Real.toNNReal_coe]
    exact d.continuous.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural m t)
  · simp only [comp,along,Real.toNNReal_coe]
    exact A.mart d j

theorem square_integrable (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) :
    Integrable (fun q => observableMartingale γ X f t q ^ 2) μ := by
  obtain ⟨_,D⟩ := A.data d j
  have a := D.comp_sq t
  simp only [comp,along,Real.toNNReal_coe] at a
  exact a

omit [IsFiniteMeasure μ] in
theorem product_adapted (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) :
    StronglyAdapted (Filtration.natural X m) (productProcess γ X f h) :=
  fun t => (((A.mart d j).stronglyAdapted t).mul
    ((A.mart e k).stronglyAdapted t)).sub (A.adapted_primitive
      (bracketDensity_measurable γ d e) t)

theorem square_product (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) :
    Martingale (productProcess γ X f f) (Filtration.natural X m) μ := by
  obtain ⟨C,D⟩ := A.data d j
  let Y := along X f
  let g := along X (generator γ n f)
  let Z (t : ℝ≥0) (q : Ω) :=
    comp (Y q) (g q) t ^ 2 - Y q t ^ 2 + 2 * prim (Y q * g q) t
  have i (t : ℝ≥0) : Integrable (Z t) μ := by
    have a : Integrable (fun q => Y q t ^ 2) μ := by
      refine (integrable_const (C^2)).mono'
        (((D.adapted t).mono ((Filtration.natural X m).le t)).aestronglyMeasurable.pow 2)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (D.bound _ _) 2
    exact ((D.comp_sq t).sub a).add ((D.prod_int t).const_mul 2)
  have ad : StronglyAdapted (Filtration.natural X m) Z := by
    intro t
    have a := A.adapted_primitive (d.continuous.measurable.mul
      (generator_meas (γ := γ) d)) t
    exact ((((D.mart.stronglyAdapted t).pow 2).sub ((D.adapted t).pow 2))).add
      (stronglyMeasurable_const.mul a)
  have z : Martingale Z (Filtration.natural X m) μ := by
    refine ⟨ad,fun s t l => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
      ((Filtration.natural X m).le s) (i t) (fun _ _ _ => (i s).integrableOn)
      (fun _ hB _ => (D.correction l hB).symm) (ad s).aestronglyMeasurable)⟩
  refine transfer_martingale (z.add (A.mart (show ContDiff ℝ 2 (f*f) from d.mul d) j.mul_right))
    (A.product_adapted d j d j) ?_
  intro t
  filter_upwards [(A.drift (show ContDiff ℝ 2 (f*f) from d.mul d) j.mul_right t).prod_left_ae,
      (D.drift t).prod_left_ae] with q hh i
  have b : bracket γ X f f t q =
      potential γ X (f*f) t q - 2 * prim (Y q * g q) t := by
    have k := mul_int i (D.cont q) (D.bound q)
    unfold bracket prim potential
    erw [← integral_const_mul,← integral_sub hh (k.const_mul 2)]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp only [along,bracketDensity_eq γ d d,Pi.mul_apply]
    ring
  simp only [productProcess,b,Pi.add_apply,Z,comp,Y,g,along,Real.toNNReal_coe,
    observableMartingale,potential,prim,Pi.mul_apply]
  ring

end MartingaleSystem
end KacLandau.SDE
end

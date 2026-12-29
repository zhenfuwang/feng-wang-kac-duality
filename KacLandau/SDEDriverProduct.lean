import KacLandau.SDEDriverSystem

/-! # Bilinear covariation and integrability of the edge coefficients -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE

open Approx Driver
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n : ℕ} {γ : ℝ} {f h : Config n → ℝ} {X : ℝ≥0 → Ω → Config n}
  {m : ∀ t, StronglyMeasurable (X t)}

theorem bracket_integrable_of_generator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Config n} (a : Measurable Z)
    (i : ∀ {f : Config n → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun q => generator γ n f (Z q)) μ)
    (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) :
    Integrable (fun q => bracketDensity γ f h (Z q)) μ := by
  obtain ⟨C,u⟩ := j.exists_bound_of_continuous d.continuous
  obtain ⟨D,v⟩ := k.exists_bound_of_continuous e.continuous
  refine ((i (show ContDiff ℝ 2 (f*h) from d.mul e) j.mul_right).sub
      (((i e k).bdd_mul (d.continuous.measurable.comp a).aestronglyMeasurable
        (c := C) (ae_of_all _ fun q => u _)).add
      ((i d j).bdd_mul (e.continuous.measurable.comp a).aestronglyMeasurable
        (c := D) (ae_of_all _ fun q => v _)))).congr ?_
  exact ae_of_all _ fun q => (bracketDensity_eq γ d e _).symm

theorem coefficient_sq_of_bracket {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Config n} (a : Measurable Z) (d : ContDiff ℝ 2 f)
    (b : Integrable (fun q => bracketDensity γ f f (Z q)) μ) (c : Channel n) :
    Integrable (fun q => integrand γ f c (Z q) ^ 2) μ := by
  refine b.mono' (((integrand_measurable γ d c).comp a).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun q => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact single_le_sum (f := fun r => integrand γ f r (Z q) * integrand γ f r (Z q))
    (fun i _ => mul_self_nonneg _) (mem_univ c)

namespace MartingaleSystem
variable (A : MartingaleSystem γ X m μ)
include A

omit [IsFiniteMeasure μ] in
theorem bracket_int (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) (t : ℝ≥0) :
    Integrable (fun r : ℝ × Ω => along X (bracketDensity γ f h) r.2 r.1)
      ((volume.restrict (Ioc 0 (t:ℝ))).prod μ) :=
  bracket_integrable_of_generator A.joint (fun a b => A.drift a b t) d j e k

omit [IsFiniteMeasure μ] in
theorem coefficient_sq (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (t : ℝ≥0) (c : Channel n) :
    Integrable (fun r : ℝ × Ω => integrand γ f c (X r.1.toNNReal r.2) ^ 2)
      ((volume.restrict (Ioc 0 (t:ℝ))).prod μ) :=
  coefficient_sq_of_bracket A.joint d (A.bracket_int d j d j t) c

theorem observable_add (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) (t : ℝ≥0) :
    observableMartingale γ X (f+h) t =ᵐ[μ]
      observableMartingale γ X f t + observableMartingale γ X h t := by
  filter_upwards [(A.drift d j t).prod_left_ae,(A.drift e k t).prod_left_ae] with q a b
  unfold along at a b
  simp only [observableMartingale,potential,generator_add γ d e,integral_add a b,Pi.add_apply]
  ring

theorem bracket_add (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) (t : ℝ≥0) :
    bracket γ X (f+h) (f+h) t =ᵐ[μ]
      bracket γ X f f t + bracket γ X h h t + (2:ℝ) • bracket γ X f h t := by
  filter_upwards [(A.bracket_int d j d j t).prod_left_ae,
    (A.bracket_int e k e k t).prod_left_ae,(A.bracket_int d j e k t).prod_left_ae]
    with q a b c
  unfold along at a b c
  simp only [bracket,prim,along,bracketDensity_polarize γ d e,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  erw [integral_add (a.add b) (c.const_mul 2),integral_add' a b,integral_const_mul]

/-- Each pair of martingale observables has the bracket prescribed by the
antisymmetric Kac noise, simultaneously on one filtered space. -/
theorem product_martingale (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) :
    Martingale (productProcess γ X f h) (Filtration.natural X m) μ := by
  have u := A.square_product (show ContDiff ℝ 2 (f+h) from d.add e) (j.add k)
  refine transfer_martingale
    (((u.sub (A.square_product d j)).sub (A.square_product e k)).smul (1/2))
    (A.product_adapted d j e k) ?_
  intro t
  filter_upwards [A.bracket_add d j e k t,A.observable_add d j e k t] with q b a
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,productProcess,b,a,Pi.add_apply]
  ring

end MartingaleSystem
end KacLandau.SDE
end

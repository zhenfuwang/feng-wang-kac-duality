import KacLandau.HierarchyMollCoefficient

/-! # The scalar chain rule up to the terminal trace -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Trace

structure Truncation where
  val : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ
  zero : val 0 = 0
  d : ∀ x, HasDerivAt val (first x) x
  dd : ∀ x, HasDerivAt first (second x) x
  cont : Continuous second
  bound : ∃ B, ∀ x, ‖first x‖ ≤ B
  bound₂ : ∃ B, ∀ x, ‖second x‖ ≤ B

namespace Truncation
variable (β : Truncation)

theorem continuous : Continuous β.val := continuous_iff_continuousAt.mpr fun x => (β.d x).continuousAt

theorem first_cont : Continuous β.first :=
  continuous_iff_continuousAt.mpr fun x => (β.dd x).continuousAt

theorem first_smooth : ContDiff ℝ 1 β.first := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun x => (β.dd x).differentiableAt,
    by rw [show deriv β.first = β.second from funext fun x => (β.dd x).deriv]; exact β.cont⟩

theorem lip : ∃ L : ℝ≥0, LipschitzWith L β.val := by
  obtain ⟨B,b⟩ := β.bound
  have bp := (norm_nonneg _).trans (b 0)
  refine ⟨⟨B,bp⟩,lipschitzWith_of_nnnorm_deriv_le (fun x => (β.d x).differentiableAt) ?_⟩
  intro x
  rw [(β.d x).deriv]
  exact b x

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {f : X → ℝ}

theorem lp (p : MemLp f 2 μ) : MemLp (fun x => β.val (f x)) 2 μ := by
  obtain ⟨L,h⟩ := β.lip
  refine (p.norm.const_mul (L:ℝ)).mono' (β.continuous.comp_aestronglyMeasurable
    p.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simpa only [β.zero,dist_zero_right] using h.dist_le_mul (f x) 0

theorem strong (p : Strong μ u f) :
    Strong μ (fun m x => β.val (u m x)) (fun x => β.val (f x)) := by
  obtain ⟨L,h⟩ := β.lip
  refine ⟨fun m => β.lp (p.lp m),β.lp p.limit,?_⟩
  have y := p.tendsto.const_mul ((L:ℝ)^2)
  rw [mul_zero] at y
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_) y
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((p.lp m).sub p.limit).integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
  have j := h.dist_le_mul (u m x) (f x)
  simp only [Real.dist_eq] at j
  simpa only [mul_pow,sq_abs,Pi.sub_apply] using sq_of_abs j

theorem scalar_chain {T : ℝ} {y z η ξ : ℝ → ℝ} (tp : 0 < T) (e : Ramps T y z 0)
    (i : Integrable y (times T)) (j : Integrable z (times T))
    (ac : AbsolutelyContinuousOnInterval η 0 T) (zero : η 0 = 0)
    (h : ∀ᵐ t ∂times T, HasDerivAt η (ξ t) t) :
    (∫ t, η t * β.first (y t) * z t ∂times T) =
      -(∫ t, ξ t * β.val (y t) ∂times T) := by
  have a := (intervalIntegrable_iff_integrableOn_Icc_of_le tp.le).mpr i
  have b := (intervalIntegrable_iff_integrableOn_Icc_of_le tp.le).mpr j
  have m := β.lip.choose_spec.comp_absolutelyContinuousOnInterval (version_ac 0 b)
  have q := ac.integral_mul_deriv_eq_deriv_mul m
  have eq := e.recover tp a b
  have r : (fun t => η t * β.first (y t) * z t) =ᵐ[times T]
      fun t => η t * deriv (β.val ∘ version T 0 z) t := by
    filter_upwards [eq,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (version_deriv 0 b)] with t ht it jt
    rw [((β.d _).comp t (jt (by rwa [uIcc_of_le tp.le]))).deriv,ht,mul_assoc]
  have s : (fun t => ξ t * β.val (y t)) =ᵐ[times T]
      fun t => deriv η t * (β.val ∘ version T 0 z) t := by
    filter_upwards [eq,h] with t ht jt
    rw [jt.deriv,ht,Function.comp_apply]
  rw [integral_congr_ae r,integral_congr_ae s,times,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le tp.le,
    ← intervalIntegral.integral_of_le tp.le,q]
  simp only [Function.comp_apply,version_end,β.zero,zero,mul_zero,zero_mul,sub_zero,zero_sub]

end Truncation

variable {n : ℕ} {ι : Type} [Fintype ι]

structure Probe (e : ι → Config n) (T : ℝ) (W Q : ℝ × Config n → ℝ) : Prop where
  ac : ∀ x, AbsolutelyContinuousOnInterval (fun t => W (t,x)) 0 T
  zero : ∀ x, W (0,x) = 0
  time : ∀ x, ∀ᵐ t ∂times T, HasDerivAt (fun s => W (s,x)) (Q (t,x)) t
  smooth : ∀ t, ContDiff ℝ 1 (fun x => W (t,x))
  compact : ∀ t, HasCompactSupport (fun x => W (t,x))
  bound : ∃ B, ∀ z, ‖W z‖ ≤ B
  space_lp : MemLp W 2 (space n T)
  time_lp : MemLp Q 2 (space n T)
  first : ∀ i, MemLp (fun z : ℝ × Config n => dir (e i) (fun x => W (z.1,x)) z.2) 2 (space n T)

end KacLandau.Hierarchy.Bridge.Moll
end

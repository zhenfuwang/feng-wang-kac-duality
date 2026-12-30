import KacLandau.HardAngularBasic
import KacLandau.HardScaleGenerator

/-! # Time estimates for the two compact angular tests -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open Barrier HardScale

variable {ε T c B : ℝ} {φ g : Config 2 → ℝ}
  {P : PDF (Config 2)} {F : ℝ → PDF (Config 2)}

theorem mean_bound (P : PDF (Config 2)) (b : ∀ x, ‖φ x‖ ≤ B) :
    |∫ x, φ x ∂P.prob| ≤ B := by
  simpa using norm_integral_le_of_norm_le_const (μ := P.prob) (ae_of_all _ b)

/-- The inner test is a first integral of the collision term. -/
theorem frozen (w : IntegratedWeak (gen ε 2) T P F) (d : ContDiff ℝ 2 φ)
    (k : HasCompactSupport φ) (z : ∀ x, L0 φ x = 0)
    (b : ∀ x, ‖laplacian φ x‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(∫ x, φ x ∂(F t).prob) - ∫ x, φ x ∂P.prob| ≤ ε^2 * B * T := by
  rw [(w.equation φ d k).2 t ht,add_sub_cancel_left,← Real.norm_eq_abs]
  have m : 0 ≤ B := (norm_nonneg _).trans (b 0)
  refine (norm_setIntegral_le_of_norm_le_const (C := ε^2 * B) measure_Ioc_lt_top
    (fun r _ => ?_)).trans ?_
  · change ‖∫ x, L0 φ x + ε^2 * laplacian φ x ∂(F r).prob‖ ≤ _
    simp only [z,zero_add,integral_const_mul,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (mean_bound _ b) (sq_nonneg _)
  · rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- A bounded primitive prevents a uniformly positive generator pairing
over an interval that is long enough. -/
theorem small_generator (w : IntegratedWeak (gen ε 2) T P F) (d : ContDiff ℝ 2 φ)
    (k : HasCompactSupport φ) (b : ∀ x, ‖φ x‖ ≤ B) (p : 0 < T) (l : 2*B < T*c) :
    ∃ t ∈ Ioc 0 T, (∫ x, gen ε 2 φ x ∂(F t).prob) < c := by
  obtain ⟨i,e⟩ := w.equation φ d k
  by_contra! h
  have u := setIntegral_ge_of_const_le (μ := volume) (c := c) measurableSet_Ioc
    measure_Ioc_lt_top.ne h (i.mono_set Ioc_subset_Icc_self)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left p.le,smul_eq_mul] at u
  linarith only [e T ⟨p.le,le_rfl⟩,l,u,(abs_le.mp (mean_bound P b)).1,
    (abs_le.mp (mean_bound (F T) b)).2]

theorem remove_heat (P : PDF (Config 2)) (ε : ℝ) (d : ContDiff ℝ 2 φ)
    (k : HasCompactSupport φ) (b : ∀ x, ‖laplacian φ x‖ ≤ B)
    (e : ∀ x, L0 φ x = g x) (i : Integrable g P.prob) :
    (∫ x, g x ∂P.prob) ≤ (∫ x, gen ε 2 φ x ∂P.prob) + ε^2*B := by
  have j : Integrable (laplacian φ) P.prob :=
    (laplacian_cont d).integrable_of_hasCompactSupport (laplacian_compact k)
  change _ ≤ (∫ x, L0 φ x + ε^2 * laplacian φ x ∂P.prob) + _
  simp_rw [e]
  rw [integral_add i (j.const_mul _),integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (mean_bound P b)).1 (sq_nonneg ε)]

theorem heat_small (D : ℝ) (p : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε^2 * D < c := by
  have d : Continuous (fun ε : ℝ => ε^2 * D) := by fun_prop
  exact (d.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (by simpa using p))

variable {ψ : Config 2 → ℝ}

/-- Take the observation time first, then choose a positive viscosity.
All constants may depend on the thickness of the fixed layer. -/
theorem separate (p : 0 < c)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (z : ∀ x, L0 φ x = 0)
    (a : ContDiff ℝ 2 ψ) (l : HasCompactSupport ψ) (e : ∀ x, L0 ψ x = g x)
    (v : Continuous g) (j : HasCompactSupport g) :
    ∃ T > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {P : PDF (Config 2)} {F : ℝ → PDF (Config 2)},
      IntegratedWeak (gen ε 2) T P F → 3*c/4 ≤ (∫ x, φ x ∂P.prob) →
        ∃ t ∈ Ioc 0 T, c/4 ≤ (∫ x, φ x ∂(F t).prob) - ∫ x, g x ∂(F t).prob := by
  obtain ⟨B,b⟩ := l.exists_bound_of_continuous a.continuous
  obtain ⟨U,u⟩ := (laplacian_compact k).exists_bound_of_continuous (laplacian_cont d)
  obtain ⟨V,w⟩ := (laplacian_compact l).exists_bound_of_continuous (laplacian_cont a)
  let T := (2*B+1)/(c/8)
  have m := (norm_nonneg _).trans (b 0)
  have q : 0 < T := by unfold T; positivity
  have r : 2*B < T*(c/8) := by
    unfold T
    rw [div_mul_cancel₀ _ (by positivity : c/8 ≠ 0)]
    linarith
  refine ⟨T,q,?_⟩
  filter_upwards [heat_small (U*T) (by positivity : 0 < c/4),
    heat_small V (by positivity : 0 < c/8)] with ε h₁ h₂
  intro P F f init
  obtain ⟨t,ht,y⟩ := small_generator f a l b q r
  have y₁ := frozen f d k z u (Ioc_subset_Icc_self ht)
  have y₂ := remove_heat (F t) ε a l w e (v.integrable_of_hasCompactSupport j)
  refine ⟨t,ht,?_⟩
  linarith only [init,y,y₂,(abs_le.mp y₁).1,h₁,h₂]

end KacLandau.Hard
end

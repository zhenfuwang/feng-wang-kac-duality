import KacLandau.HierarchyMollDerivative
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Passing to the limit in pairings and bounded nonlinear factors -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge.Moll
namespace Strong

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u v : ℕ → X → ℝ} {f g : X → ℝ}

theorem const (i : MemLp f 2 μ) : Strong μ (fun _ => f) f := by
  refine ⟨fun _ => i,i,?_⟩
  simp

theorem along (h : Strong μ u f) {σ : ℕ → ℕ} (strict : StrictMono σ) :
    Strong μ (fun m => u (σ m)) f :=
  ⟨fun _ => h.lp _,h.limit,h.tendsto.comp strict.tendsto_atTop⟩

theorem lp_limit (h : Strong μ u f) :
    Tendsto (fun m => (h.lp m).toLp (u m)) atTop (𝓝 (h.limit.toLp f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := h.tendsto.sqrt
  rw [Real.sqrt_zero] at t
  refine t.congr fun m => ?_
  rw [← MemLp.toLp_sub,← Real.sqrt_sq (norm_nonneg _),norm_sq]
  rfl

theorem of_lp_limit (a : ∀ m, MemLp (u m) 2 μ) (b : MemLp f 2 μ)
    (h : Tendsto (fun m => (a m).toLp (u m)) atTop (𝓝 (b.toLp f))) : Strong μ u f := by
  have t := (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at t
  refine ⟨a,b,t.congr fun m => ?_⟩
  rw [← MemLp.toLp_sub,norm_sq]
  rfl

theorem subsequence (h : Strong μ u f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun m => u (σ m) x) atTop (𝓝 (f x)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ENNReal) ≠ 0)
    (fun m => (h.lp m).aestronglyMeasurable) h.limit.aestronglyMeasurable ?_).exists_seq_tendsto_ae
  have t := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp h.lp_limit)
  rw [ENNReal.ofReal_zero] at t
  exact t.congr fun m => by
    rw [← MemLp.toLp_sub,Lp.norm_toLp,ENNReal.ofReal_toReal ((h.lp m).sub h.limit).eLpNorm_ne_top]

theorem congr (h : Strong μ u f) (a : ∀ m, u m =ᵐ[μ] v m) (b : f =ᵐ[μ] g) :
    Strong μ v g := by
  refine ⟨fun m => (h.lp m).ae_eq (a m),h.limit.ae_eq b,h.tendsto.congr fun m => ?_⟩
  exact integral_congr_ae (((a m).sub b).pow_const 2)

theorem add (h : Strong μ u f) (k : Strong μ v g) :
    Strong μ (fun m x => u m x + v m x) (fun x => f x + g x) := by
  change Strong μ (fun m => u m + v m) (f+g)
  refine of_lp_limit (fun m => (h.lp m).add (k.lp m)) (h.limit.add k.limit) ?_
  exact h.lp_limit.add k.lp_limit

theorem sub (h : Strong μ u f) (k : Strong μ v g) :
    Strong μ (fun m x => u m x - v m x) (fun x => f x - g x) := by
  change Strong μ (fun m => u m - v m) (f-g)
  refine of_lp_limit (fun m => (h.lp m).sub (k.lp m)) (h.limit.sub k.limit) ?_
  exact h.lp_limit.sub k.lp_limit

theorem sum {ι : Type} (s : Finset ι) {U : ι → ℕ → X → ℝ} {F : ι → X → ℝ}
    (h : ∀ i, Strong μ (U i) (F i)) :
    Strong μ (fun m x => ∑ i ∈ s, U i m x) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const (MemLp.zero)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem inner_eq (a : MemLp f 2 μ) (b : MemLp g 2 μ) :
    ⟪a.toLp f,b.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((a.coeFn_toLp.and b.coeFn_toLp).mono fun x e => by
    simp only [Real.inner_apply,e.1,e.2])

theorem pair (h : Strong μ u f) (k : Strong μ v g) :
    Tendsto (fun m => ∫ x, u m x * v m x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have t := h.lp_limit.inner (𝕜 := ℝ) k.lp_limit
  simpa only [inner_eq] using t

theorem bound_mul (a : MemLp f 2 μ) (b : AEStronglyMeasurable g μ)
    {C : ℝ} (r : ∀ x, ‖g x‖ ≤ C) : MemLp (fun x => g x * f x) 2 μ :=
  a.mul (memLp_top_of_bound b C (ae_of_all _ r))

theorem multiplier (h : Strong μ u f) (m : ∀ j, AEStronglyMeasurable (v j) μ)
    (b : AEStronglyMeasurable g μ) (t : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (g x)))
    {C : ℝ} (r : ∀ j x, ‖v j x‖ ≤ C) (s : ∀ x, ‖g x‖ ≤ C) :
    Strong μ (fun j x => v j x * u j x) (fun x => g x * f x) := by
  have i (j) := bound_mul (h.lp j) (m j) (r j)
  have l (j) := bound_mul h.limit (m j) (r j)
  have k := bound_mul h.limit b s
  have q (j x) : ((v j x - g x) * f x)^2 ≤ (C+C)^2 * f x ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_of_abs ((abs_sub _ _).trans
      (add_le_add ((Real.norm_eq_abs _).symm.le.trans (r j x))
        ((Real.norm_eq_abs _).symm.le.trans (s x))))) (sq_nonneg _)
  have d : Tendsto (fun j => ∫ x, ((v j x - g x) * f x)^2 ∂μ) atTop
      (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (C+C)^2 * f x ^ 2)
      (fun j => ((((m j).sub b).mul h.limit.aestronglyMeasurable).aemeasurable.pow_const 2).aestronglyMeasurable)
      (h.limit.integrable_sq.const_mul _) (fun j => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact q j x
    filter_upwards [t] with x hx
    simpa using (((hx.sub_const (g x)).mul_const (f x)).pow 2)
  rw [integral_zero] at d
  have z : Strong μ (fun j x => v j x * f x) (fun x => g x * f x) :=
    ⟨l,k,by simpa only [sub_mul] using d⟩
  have w : Strong μ (fun j x => v j x * u j x - v j x * f x) (fun _ => 0) := by
    refine ⟨fun j => (i j).sub (l j),MemLp.zero,?_⟩
    simp only [sub_zero,← mul_sub]
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
      (show Tendsto (fun j => C^2 * ∫ x, (u j x - f x)^2 ∂μ) atTop (𝓝 0) by
        simpa using h.tendsto.const_mul (C^2))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((h.lp j).sub h.limit).integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_of_abs ((Real.norm_eq_abs _).symm.le.trans (r j x)))
      (sq_nonneg _)
  simpa only [sub_add_cancel,zero_add] using w.add z

end Strong
end KacLandau.Hierarchy.Bridge.Moll
end

import KacLandau.ParabolicSpatial

/-! # Translated tests and the Laplacian of compactly supported data -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}


theorem reflected_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Config n → E} (h : Differentiable ℝ g) (x y : Config n) :
    fderiv ℝ (fun z => g (x-z)) y = -fderiv ℝ g (x-y) := by
  have z := (h _).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  exact z.fderiv.trans (by ext; simp)

theorem lap_reflect (h : ContDiff ℝ 2 f) (x y : Config n) :
    laplacian (fun z => f (x-z)) y = laplacian f (x-y) := by
  have e := h.differentiable (by decide)
  have a := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  unfold laplacian
  rw [show fderiv ℝ (fun z => f (x-z)) = fun z => -fderiv ℝ f (x-z) from
    funext (reflected_deriv e x)]
  simp only [fderiv_fun_neg,reflected_deriv a,neg_neg]

theorem lap_local (d : ℝ) (hd : 0 ≤ d) (h : ContDiff ℝ 2 f)
    (k : HasCompactSupport f) (x : Config n) :
    laplacian (heat d f) x = heat d (laplacian f) x := by
  rcases hd.eq_or_lt with u|u
  · subst d
    simp only [show heat 0 f = f from funext (heat_zero f),heat_zero]
  rw [lap_repr u (h.continuous.integrable_of_hasCompactSupport k) x,convolution u]
  have z := laplacian_symmetry h ((K_smooth d).comp
    (show ContDiff ℝ 2 (fun y : Config n => x-y) from contDiff_const.sub contDiff_id)) k
  simpa only [Function.comp_def,lap_reflect (K_smooth d),mul_comm] using z

theorem localize (h : ContDiff ℝ 2 f) (x : Config n) :
    ∃ g : Config n → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ y, ‖x-y‖ ≤ 2 → f y = g y := by
  obtain ⟨A,b⟩ := (isCompact_closedBall x 2).bddAbove_image energy_cont.continuousOn
  obtain ⟨j,c⟩ := exists_nat_gt A
  refine ⟨_,(shellCut_smooth j).mul h,(shellCut_support j).mul_right,fun y hy => ?_⟩
  have a : y ∈ Metric.closedBall x 2 := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]; exact hy
  have z : shellCut j y = 1 := by
    apply (shellBump j).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    change energy y ≤ j + 1
    exact (show energy y ≤ A from b (mem_image_of_mem _ a)).trans
      (c.le.trans (le_add_of_nonneg_right zero_le_one))
  rw [z,one_mul]

end KacLandau.Barrier.Heat
end

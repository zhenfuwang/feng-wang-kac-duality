import KacLandau.JointFisher

/-! # Smooth division by a linear coordinate vanishing on a hyperplane -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


theorem param {A : Config n → ℝ → ℝ} (d : ContDiff ℝ 1 (Function.uncurry A)) :
    ContDiff ℝ 1 (fun x => ∫ t in Icc (0:ℝ) 1, A x t) := by
  let M := ContinuousLinearMap.inl ℝ (Config n) ℝ
  let D (x : Config n) (t : ℝ) := (fderiv ℝ (Function.uncurry A) (x,t)).comp M
  have c : Continuous (Function.uncurry D) :=
    (d.continuous_fderiv (by decide)).clm_comp continuous_const
  have e (x : Config n) : HasFDerivAt (fun y => ∫ t in Icc (0:ℝ) 1, A y t)
      (∫ t in Icc (0:ℝ) 1, D x t) x := by
    obtain ⟨U,k,m⟩ := exists_compact_mem_nhds x
    obtain ⟨C,h⟩ := (k.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      c.continuousOn
    have b (y : Config n) : Continuous (A y) := d.continuous.comp (continuous_const.prodMk continuous_id)
    have j : Continuous (D x) := c.comp (continuous_const.prodMk continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := D) m
      (.of_forall fun y => (b y).aestronglyMeasurable)
      ((b x).continuousOn.integrableOn_compact isCompact_Icc)
      j.aestronglyMeasurable ?_ (integrableOn_const (C := C) isCompact_Icc.measure_ne_top)
      (ae_of_all _ fun t y _ => ?_)
    · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => h (y,t) ⟨hy,ht⟩
    exact (d.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y))
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (e x).differentiableAt,?_⟩
  simp_rw [funext (fun x => (e x).fderiv)]
  exact continuous_parametric_integral_of_continuous c isCompact_Icc

theorem divide (d : ContDiff ℝ 2 f) (l : Config n →L[ℝ] ℝ) (e : Config n)
    (h : l e = 1) (v : ∀ x, l x = 0 → f x = 0) :
    ∃ q : Config n → ℝ, ContDiff ℝ 1 q ∧ ∀ x, f x = l x * q x := by
  let p (x : Config n) (t : ℝ) := x + (t-1) • (l x • e)
  let A (x : Config n) (t : ℝ) := fderiv ℝ f (p x t) e
  have c : ContDiff ℝ 1 (Function.uncurry A) := by
    have u : ContDiff ℝ 1 (Function.uncurry p) := by unfold Function.uncurry p; fun_prop
    exact ((d.fderiv_right (m := 1) (by norm_num)).comp u).clm_apply contDiff_const
  refine ⟨_,param c,fun x => ?_⟩
  have b (t : ℝ) : HasDerivAt (f ∘ p x) (l x * A x t) t := by
    have g : HasDerivAt (p x) (l x • e) t := by
      simpa [p] using (((hasDerivAt_id' t).sub_const 1).smul_const (l x • e)).const_add x
    simpa only [A,map_smul,smul_eq_mul] using
      (d.differentiable (by decide) (p x t)).hasFDerivAt.comp_hasDerivAt t g
  have j : Continuous (A x) := c.continuous.comp (continuous_const.prodMk continuous_id)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => b t)
    ((j.const_mul _).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul,Function.comp_apply,Function.comp_apply,
    v (p x 0) (by simp [p,h]),sub_zero,show p x 1 = x by simp [p]] at r
  exact r.symm

end KacLandau.JointFisher.Angular.Full
end

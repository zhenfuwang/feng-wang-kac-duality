import KacLandau.SDEContinuitySplit
import KacLandau.SDEContinuityEstimate

/-!
# Uniform fourth moments up to and including the Coulomb endpoint

Use the near/far decomposition with δ = (t-s)^(1/5) to obtain exponent
6/5 in time. The stronger 3/2 exponent for γ ≥ -2 is available separately.
-/

noncomputable section
open MeasureTheory Set
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

theorem PathSolution.uniform_fourth (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (v : Test (Config n)) (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → t-s ≤ δ^5 →
      (∫ q, ‖v (eval t q) - v (eval s q)‖^4 ∂(Q : Measure (Trajectory n))) ≤ (t-s)*δ*R := by
  obtain ⟨C,B,c,j,z0⟩ := quartic_split lo hi v d k
  let R := M^n * lOne B + variationRate γ M v.val * C
  have z : 0 ≤ variationRate γ M v.val :=
    add_nonneg (mul_nonneg (by positivity) (lOne_nn _))
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (lOne_nn _)))
  refine ⟨R,add_nonneg (mul_nonneg (by positivity) (lOne_nn _)) (mul_nonneg z c),?_⟩
  intro s t p l δ e small r
  rw [a.fourth_identity b h lo hi p l v d k]
  let μ := (Q : Measure (Trajectory n))
  have bound (u : ℝ) (hu : u ∈ Ioc s t) :
      ‖∫ q, quartic γ v.val (eval u q) (v (eval s q)) ∂μ‖ ≤ δ*R := by
    obtain ⟨y⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    have i := (a.law u).integrable_comp_of_integrable (y.expect_int j)
    have g : Integrable (fun q => (v (eval u q) - v (eval s q))^2) μ := by
      refine (integrable_const (1:ℝ)).mono'
        (((d.continuous.comp (eval_cont u)).sub
          (d.continuous.comp (eval_cont s))).pow 2).aestronglyMeasurable
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),sq_le_one_iff_abs_le_one,abs_le]
      constructor <;> linarith [v.nonneg (eval u q),v.le_one (eval u q),
        v.nonneg (eval s q),v.le_one (eval s q)]
    rw [Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((i.const_mul δ).add ((g.mul_const C).div_const (δ^4)))
        (ae_of_all _ fun q => z0 _ _ e small)).trans ?_)
    erw [integral_add (i.const_mul δ) ((g.mul_const C).div_const (δ^4)),integral_const_mul,integral_div,integral_mul_const,
      mp_int (a.law u) (y.expect_int j),y.expect]
    unfold R
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pair_le j y.test)) y.pos.le) e.le) ?_
    rw [div_le_iff₀ (by positivity)]
    have j0 := a.increment_second b h lo hi p hu.1.le v d k
    have z1 := j0.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right hu.2 s).trans r) z)
    exact (mul_le_mul_of_nonneg_right z1 c).trans_eq (by ring)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top bound).trans ?_
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l)]
  exact le_of_eq (by ring)

end KacLandau.SDE.Approx
end

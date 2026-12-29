import KacLandau.SDEContinuityFourth

/-! # A fourth-moment estimate of order 3/2 -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T s t : ℝ}

def major (γ : ℝ) (f : Config n → ℝ) (x : Config n) :=
  36 * (generator γ n (fun z => f z^2) x)^2 + 144 * (generator γ n f x)^2

private theorem young {x y u v δ : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1)
    (p : 0 < δ) :
    |(x-y)^2 * (6*u-(8*x+4*y)*v)| ≤ δ*(36*u^2 + 144*v^2) + (x-y)^2 / δ := by
  have h : (8*x + 4*y)^2 ≤ 12^2 := pow_le_pow_left₀ (by linarith [a.1,b.1])
    (by linarith [a.2,b.2]) _
  have g : (6*u-(8*x+4*y)*v)^2 ≤ 2*(36*u^2 + 144*v^2) := by
    nlinarith [sq_nonneg (6*u+(8*x+4*y)*v),mul_le_mul_of_nonneg_right h (sq_nonneg v)]
  have j : (x-y)^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one,abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),← sub_le_iff_le_add',le_div_iff₀ p]
  have y' := sq_nonneg ((x-y)^2 - δ * |6*u-(8*x+4*y)*v|)
  rw [sub_sq,mul_pow,sq_abs] at y'
  nlinarith only [y',mul_le_mul_of_nonneg_left g (sq_nonneg δ),
    mul_le_mul_of_nonneg_right j (sq_nonneg (x-y)),sq_nonneg (x-y)]

def fourthRate (γ M : ℝ) (f : Config n → ℝ) :=
  M^n * lOne (major γ f) + variationRate γ M f

theorem fourth_nn (γ : ℝ) (b : 0 < M) (f : Config n → ℝ) :
    0 ≤ fourthRate γ M f := by
  unfold fourthRate variationRate
  exact add_nonneg (mul_nonneg (by positivity) (lOne_nn _))
    (add_nonneg (mul_nonneg (by positivity) (lOne_nn _))
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (lOne_nn _))))

theorem PathSolution.fourth_bound (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -2 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (l : s ≤ t) (v : Test (Config n))
    (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val)
    {δ : ℝ} (e : 0 < δ) (r : t-s ≤ δ^2) :
    (∫ q, ‖v (eval t q) - v (eval s q)‖^4 ∂(Q : Measure (Trajectory n))) ≤
      (t-s)*δ*fourthRate γ M v.val := by
  rw [a.fourth_identity b h (by linarith) hi p l v d k]
  have j : Integrable (major γ v.val) := by
    have s2 : HasCompactSupport (fun z => v z ^ 2) := by
      simp_rw [sq]
      exact k.mul_right
    exact ((generator_square lo hi (d.pow 2) s2).const_mul _).add
      ((generator_square lo hi d k).const_mul _)
  let μ := (Q : Measure (Trajectory n))
  have bound (u : ℝ) (hu : u ∈ Ioc s t) :
      ‖∫ q, quartic γ v.val (eval u q) (v (eval s q)) ∂μ‖ ≤ δ*fourthRate γ M v.val := by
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
        ((i.const_mul δ).add (g.div_const δ))
        (ae_of_all _ fun q => young (v.bound _) (v.bound _) e)).trans ?_)
    erw [integral_add (i.const_mul δ) (g.div_const δ),integral_const_mul,integral_div,
      mp_int (a.law u) (y.expect_int j),y.expect,fourthRate,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pair_le j y.test)) y.pos.le) e.le) ?_
    refine (div_le_div_of_nonneg_right
      (a.increment_second b h (by linarith) hi p hu.1.le v d k) e.le).trans ?_
    rw [div_le_iff₀ e]
    have z : 0 ≤ variationRate γ M v.val :=
      add_nonneg (mul_nonneg (by positivity) (lOne_nn _))
        (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (lOne_nn _)))
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) z).trans
      (by nlinarith [mul_le_mul_of_nonneg_left r z])
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top bound).trans ?_
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l)]
  exact le_of_eq (by ring)

end KacLandau.SDE.Approx
end

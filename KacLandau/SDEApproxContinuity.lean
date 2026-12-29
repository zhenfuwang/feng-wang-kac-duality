import KacLandau.SDEApproxCovariance

/-!
# Second moments of increments

The generator is merely integrable in space. Uniform density bounds
nevertheless give linear growth of the mean squared increments of
compact C² observables, uniformly over starting times.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T s t : ℝ}

theorem PathSolution.increment_bound (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (l : s ≤ t)
    (w : Test (Trajectory n)) (c : Continuous w.val) (r : Before s w)
    {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    |∫ q, (φ (eval t q) - φ (eval s q)) * w q ∂(Q : Measure (Trajectory n))| ≤
      M^n * lOne (generator γ n φ) * (t-s) := by
  rw [(a.martingale b h lo hi s t p l w c r φ d k).2,← Real.norm_eq_abs]
  have i := generator_int lo hi d k
  have bound (u : ℝ) (_ : u ∈ Ioc s t) :
      ‖∫ q, generator γ n φ (eval u q) * w q ∂(Q : Measure (Trajectory n))‖ ≤
        M^n * lOne (generator γ n φ) := by
    obtain ⟨y⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    have v := (a.law u).integrable_comp_of_integrable (y.expect_int i)
    rw [Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ (b :=
      ∫ q, |generator γ n φ (eval u q)| ∂(Q : Measure (Trajectory n))) ?_)
    · refine integral_mono (w.mul v).abs v.abs fun q => ?_
      change |generator γ n φ _ * w q| ≤ |generator γ n φ _|
      rw [abs_mul,abs_of_nonneg (w.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (w.le_one _)
    · rw [mp_int (a.law u) (y.expect_int i.abs),y.expect]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((pair_le i.abs y.test).trans ?_)) y.pos.le
      simp [lOne]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top bound).trans ?_
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l)]

def variationRate (γ M : ℝ) (φ : Config n → ℝ) :=
  M^n * lOne (generator γ n (φ*φ)) + 2 * (M^n * lOne (generator γ n φ))

theorem PathSolution.increment_second (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (l : s ≤ t) (v : Test (Config n))
    (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val) :
    (∫ q, (v (eval t q) - v (eval s q))^2 ∂(Q : Measure (Trajectory n))) ≤
      variationRate γ M v.val * (t-s) := by
  let w := v.comp (eval_cont s).measurable
  have cw : Continuous w.val := d.continuous.comp (eval_cont s)
  have r : Before s w := fun x y e => congrArg v.val (e s le_rfl)
  have u := a.increment_bound b h lo hi p l w cw r d k
  have y := a.increment_bound b h lo hi p l (Test.one _)
    continuous_const (fun _ _ _ => rfl) (d.mul d) k.mul_right
  let μ := (Q : Measure (Trajectory n))
  let X (u : ℝ) := v.comp (eval_cont u).measurable
  have z (u : ℝ) := (X u).integrable μ
  have j (u : ℝ) (q : Trajectory n) : X u q = v (eval u q) := rfl
  have i := ((X t).mul (z t)).sub' ((X s).mul (z s))
  have m := ((X s).mul ((z t).sub' (z s))).const_mul (2:ℝ)
  simp only [j] at i m
  simp only [w,Test.comp_apply] at u
  simp only [Test.one,mul_one] at y
  have e (q : Trajectory n) : (v (eval t q) - v (eval s q))^2 =
      (v (eval t q) * v (eval t q) - v (eval s q) * v (eval s q)) -
        2 * ((v (eval t q) - v (eval s q)) * v (eval s q)) := by ring
  simp_rw [e]
  rw [integral_sub i m,integral_const_mul,variationRate,add_mul]
  linarith! [(abs_le.mp u).1,(abs_le.mp y).2]

theorem PathSolution.mean_square (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (v : Test (Config n)) (d : ContDiff ℝ 2 v.val)
    (k : HasCompactSupport v.val) :
    Tendsto (fun t => ∫ q, (v (eval t q) - v (eval s q))^2 ∂(Q : Measure (Trajectory n)))
      (𝓝[Ici 0] s) (𝓝 0) := by
  have y : Tendsto (fun t => variationRate γ M v.val * |t-s|) (𝓝[Ici 0] s) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 s)).sub_const s).abs.const_mul
      (variationRate γ M v.val)).mono_left (nhdsWithin_le_nhds (s := Ici 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases le_total s t with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact a.increment_second b h lo hi p l v d k
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    have z (q : Trajectory n) : (v (eval t q) - v (eval s q))^2 =
        (v (eval s q) - v (eval t q))^2 := by ring
    simp_rw [z]
    exact a.increment_second b h lo hi ht l v d k

end KacLandau.SDE.Approx
end

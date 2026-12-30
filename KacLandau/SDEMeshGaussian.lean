import KacLandau.SDEJointProjection

/-! # Characteristic functions of restricted vector increments -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.ArrayLaw
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
  {B : Set Ω} {s t : ℝ≥0}


theorem gaussian_cf (l : s ≤ t) (θ : EuclideanSpace ℝ (Channel n)) :
    charFun ((Measure.pi (fun _ : Channel n => gaussianReal 0 (t-s))).map
      (WithLp.toLp 2)) θ =
      (Real.exp (-(∑ c, (θ c)^2) * ((t:ℝ)-s)/2) : ℂ) := by
  rw [charFun_pi,Complex.ofReal_exp]
  simp only [charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    ← Complex.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum]
  rw [NNReal.coe_sub l]
  push_cast
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
theorem restricted_cf (c : JointCF Y F μ) (l : s ≤ t) (b : MeasurableSet[F s] B)
    {D : Ω → Channel n → ℝ} (d : Measurable D)
    (w : ∀ q i, D q i = Y i t q - Y i s q) (θ : EuclideanSpace ℝ (Channel n)) :
    charFun (((μ.restrict B).map D).map (WithLp.toLp 2)) θ =
      (μ.real B : ℂ) * (Real.exp (-(∑ i, (θ i)^2) * ((t:ℝ)-s)/2) : ℂ) := by
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) d,charFun_apply,
    integral_map (((WithLp.measurable_toLp 2 _).comp d).aemeasurable)
      (by fun_prop : Continuous (fun x => Complex.exp ((⟪x,θ⟫ : ℝ) * Complex.I))).aestronglyMeasurable]
  simp only [Function.comp_apply,PiLp.inner_apply,Real.inner_apply,w]
  simpa only [mul_comm] using c θ s t l B b

theorem restricted_law (c : JointCF Y F μ) (l : s ≤ t) (b : MeasurableSet[F s] B)
    {D : Ω → Channel n → ℝ} (d : Measurable D)
    (w : ∀ q i, D q i = Y i t q - Y i s q) :
    (μ.restrict B).map D = μ B • Measure.pi (fun _ : Channel n => gaussianReal 0 (t-s)) := by
  let P := Measure.pi (fun _ : Channel n => gaussianReal 0 (t-s))
  have j : IsFiniteMeasure (μ B • P) := ⟨by simp [P,measure_lt_top]⟩
  have a : ((μ.restrict B).map D).map (WithLp.toLp 2) = (μ B • P).map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    rw [restricted_cf c l b d w,Measure.map_smul _ (WithLp.measurable_toLp 2 _).aemeasurable,
      charFun_apply,integral_smul_measure,← charFun_apply,Complex.real_smul,gaussian_cf l]
    rfl
  have v := congrArg (Measure.map (WithLp.ofLp (p := 2))) a
  have inv : (WithLp.ofLp ∘ WithLp.toLp 2 : (Channel n → ℝ) → (Channel n → ℝ)) = id := rfl
  simpa only [Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _),
    inv,Measure.map_id] using v

end KacLandau.SDE.Driver.ArrayLaw
end

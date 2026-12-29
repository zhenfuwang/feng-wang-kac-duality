import KacLandau.SDEContinuityCoulomb
import KacLandau.SDEContinuityGrid

/-! # Continuous modifications for compact C² tests -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

def smoothed (v : Test (Config n)) (t : ℝ≥0) (q : Trajectory n) :=
  GridLimit.version t (fun u => v (eval u q))

theorem smoothed_meas (v : Test (Config n)) (t : ℝ≥0) : Measurable (smoothed v t) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun m q => GridLimit.sample (fun u => v (eval u q)) m t)
    (fun _ => (v.meas.comp (eval_cont _).measurable).stronglyMeasurable)).measurable

theorem PathSolution.smoothed_test (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (v : Test (Config n)) (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val) :
    (∀ᵐ q ∂(Q : Measure (Trajectory n)), Continuous (fun t => smoothed v t q)) ∧
    ∀ t : ℝ≥0, ∀ᵐ q ∂(Q : Measure (Trajectory n)), v (eval t q) = smoothed v t q := by
  let μ := (Q : Measure (Trajectory n))
  let X (q : Trajectory n) (t : ℝ≥0) := v (eval t q)
  obtain ⟨C,cn,cf⟩ := a.uniform_fourth b h lo hi v d k
  have y (s t : ℝ≥0) (m : ℕ) (g : dist (s:ℝ) (t:ℝ) ≤ (1/33554432:ℝ)^m) :
      Integrable (fun x => ‖X x s - X x t‖^4) μ ∧
      (∫ x, ‖X x s - X x t‖^4 ∂μ) ≤ dist (s:ℝ) (t:ℝ) * (1/32:ℝ)^m * C := by
    constructor
    · have c : Continuous (fun x => ‖X x s - X x t‖^4) :=
        ((d.continuous.comp (eval_cont _)).sub (d.continuous.comp (eval_cont _))).norm.pow 4
      refine (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [Real.norm_eq_abs,abs_le]
      unfold X
      constructor <;> linarith [v.nonneg (eval s x),v.le_one (eval s x),
        v.nonneg (eval t x),v.le_one (eval t x)]
    have z : (1/33554432:ℝ)^m = ((1/32:ℝ)^m)^5 := by rw [← pow_mul,mul_comm m,pow_mul]; norm_num
    rw [Real.dist_eq,z] at g
    rw [Real.dist_eq]
    rcases le_total (t:ℝ) (s:ℝ) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)] at g ⊢
      exact cf t.coe_nonneg l (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) g
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)] at g ⊢
      simp_rw [norm_sub_rev (X _ s)]
      exact cf s.coe_nonneg l (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) g
  exact ⟨GridLimit.continuous_version y,GridLimit.sampled y cn⟩

end KacLandau.SDE.Approx
end

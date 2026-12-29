import KacLandau.WeakSquare
import KacLandau.Article

/-! # The weighted Sobolev interpretation of initial Fisher information

A weak gradient of the square root with finite weighted L² norm gives
a weak score. This also treats data that vanish on sets of positive measure.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

def RootFisher (γ : ℝ) (P : PDF Velocity) :=
  ∃ g : Velocity → Vec, (∀ i, Measurable (fun v => g v i)) ∧
    (∀ i, WeakPartial i (fun v => √(P v)) (fun v => g v i)) ∧
    Integrable (fun v => br (fisherOrder γ) v * vecSq (g v))

variable {P : PDF Velocity} {γ T M : ℝ}

theorem PDF.root_L2 (P : PDF Velocity) : MemLp (fun v => √(P v)) 2 := by
  rw [memLp_two_iff_integrable_sq P.meas.sqrt.aestronglyMeasurable]
  simpa only [Real.sq_sqrt (P.nonneg _)] using! P.int

theorem HighMoment.root_int (h : HighMoment γ P) : Integrable (fun v => √(P v)) := by
  obtain ⟨m,d,b⟩ := h
  have j := P.expect_int.mp (br_int_mono b (show 4 ≤ m by linarith [momentOrder_ge γ]))
  refine (j.fun_add decay_int).mono_nonneg P.meas.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun x => ?_)
  have k := size_pos x
  have y : br 4 x = size x ^ 2 := by norm_num [br]
  rw [y,decay,← mul_le_mul_iff_left₀ (pow_pos k 2),add_mul,one_div_mul_cancel (by positivity)]
  nlinarith only [sq_nonneg (√(P x) * size x ^ 2 - 1),
    congrArg (· * (size x ^ 2)^2) (Real.sq_sqrt (P.nonneg x)),
    mul_nonneg (P.nonneg x) (sq_nonneg (size x ^ 2))]

theorem RootFisher.score (h : RootFisher γ P) (m : HighMoment γ P) : FiniteFisher γ P := by
  obtain ⟨g,w,d,z⟩ := h
  let p (v : Velocity) (i : Axis) := 2 * g v i / √(P v)
  have k (i) : Measurable (fun v => p v i) := (measurable_const.mul (w i)).div P.meas.sqrt
  have L (i) : MemLp (fun v => g v i) 2 := by
    rw [memLp_two_iff_integrable_sq (w i).aestronglyMeasurable]
    exact z.mono_nonneg ((w i).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun v => (vecSq_le (g v) i).trans
        (le_mul_of_one_le_left (vecSq_nn _) (br_ge ((theta_nn γ).trans (theta_fisher γ)) _)))
  refine ⟨p,k,fun i => ?_,?_⟩
  · have e (x) : P x * p x i = 2 * √(P x) * g x i := by
      by_cases s : P x = 0
      · simp [s]
      have q := Real.sqrt_pos.2 ((P.nonneg x).lt_of_ne' s)
      unfold p
      field_simp
      rw [Real.sq_sqrt (P.nonneg x)]
      ring
    have a := WeakPair.square (d i) m.root_int P.root_L2 (L i)
    simp only [Real.sq_sqrt (P.nonneg _)] at a
    simpa only [e] using a
  · rw [P.expect_int]
    refine (z.const_mul 4).mono_nonneg ?_ (ae_of_all _ (infoDensity_nn γ P p))
      (ae_of_all _ fun v => ?_)
    · have e : Measurable (fun v => vecSq (p v)) :=
        Finset.measurable_fun_sum _ fun i _ => (k i).pow_const _
      exact (P.meas.mul ((br_cont _).measurable.mul e)).aestronglyMeasurable
    by_cases s : P v = 0
    · rw [s,zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (br_pos _ _).le (vecSq_nn _))
    have q := Real.sqrt_pos.2 ((P.nonneg v).lt_of_ne' s)
    have e : P v * vecSq (p v) = 4 * vecSq (g v) := by
      unfold vecSq p
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [div_pow,Real.sq_sqrt (P.nonneg v)]
      field_simp
      ring
    rw [mul_left_comm, e, mul_left_comm]

namespace Article

variable {f : Curve} {a : ScalarField} {F : Ensemble}

/-- Alternative theorem with the Sobolev gradient of √f₀ in the hypotheses. -/
theorem sqrt_version (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : RootFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    UniformChaos T F f :=
  bounded_tests h (info.score moment) moment p sys

/-- Coulomb endpoint, with the two exponents made explicit. -/
theorem coulomb (h : SmoothSolution (-3) M f a) (sys : CbFamily (-3) T (f 0) F)
    (g : Velocity → Vec) (meas : ∀ i, Measurable (fun v => g v i))
    (weak : ∀ i, WeakPartial i (fun v => √(f 0 v)) (fun v => g v i))
    (fisher : Integrable (fun v => br 3 v * vecSq (g v)))
    {m : ℝ} (hm : 6 < m) (moment : Integrable (br m) (f 0).prob) (p : 0 < T) :
    UniformChaos T F f := by
  refine sqrt_version h sys ⟨g,meas,weak,?_⟩ ⟨m,?_,moment⟩ p
  · simpa only [show fisherOrder (-3) = 3 by norm_num [fisherOrder]] using fisher
  · simpa only [show momentOrder (-3) = 6 by norm_num [momentOrder]] using hm

end Article

end KacLandau
end

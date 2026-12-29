import KacLandau.Schwartz
import KacLandau.Partial
import KacLandau.Rotation

/-! # A normalized Maxwellian in Schwartz space

A concrete instance for checking the analytic hypotheses. The normalizing
constant is defined by integration. Its value is immaterial. -/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff SchwartzMap
namespace KacLandau.Equilibrium

def weight (x : Velocity) := Real.exp (-(1/2 * size x))

theorem pos (x) : 0 < weight x := Real.exp_pos _

theorem smooth : ContDiff ℝ ∞ weight :=
  ((contDiff_const.mul (contDiff_const.add (contDiff_id.norm_sq ℝ))).neg).exp

theorem rapid : Rapid weight := by
  refine ⟨smooth.continuous, fun k => ⟨2^k * k.factorial, by positivity, fun x => ?_⟩⟩
  rw [Real.norm_of_nonneg (pos x).le,weight,Real.exp_neg,inv_eq_one_div]
  have h := size_pos x
  have u := Real.pow_div_factorial_le_exp (1/2 * size x) (by positivity) k
  rw [one_div_mul_eq_div,div_pow] at u
  have m : 0 < (k.factorial : ℝ) := by positivity
  field_simp at u ⊢
  linarith

def score : Velocity →L[ℝ] Velocity →L[ℝ] ℝ := -(innerSL ℝ)

theorem gradient : fderiv ℝ weight = fun x => weight x • score x := by
  funext x
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add 1).const_smul
    (1/2 : ℝ)).neg.exp).fderiv
  refine h.trans ?_
  ext y
  simp [score, weight, size, kinetic, two_smul, smul_eq_mul]
  ring_nf
  rfl

theorem growth_score (n : ℕ) : Growth (iteratedFDeriv ℝ n score) := by
  obtain ⟨k,C,b⟩ := score.hasTemperateGrowth.2 n
  refine ⟨score.hasTemperateGrowth.1.continuous_iteratedFDeriv (by simp),
    k, |C| * 2^k, by positivity, fun x => (b x).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
    (by linarith [norm_le_size x,size_ge x]) _) (by positivity) (abs_nonneg _)

theorem derivatives (n : ℕ) : Rapid (iteratedFDeriv ℝ n weight) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have c : Continuous (iteratedFDeriv ℝ n weight) :=
      smooth.continuous_iteratedFDeriv (by simp)
    cases n with
    | zero => exact rapid.major c fun _ => norm_iteratedFDeriv_zero.le
    | succ n =>
      refine (rapid_sum (range (n+1)) (h := fun i x =>
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i weight x‖ *
          ‖iteratedFDeriv ℝ (n-i) score x‖) ?_).major c ?_
      · intro i hi
        exact ((growth_const _).mul_rapid (ih i (mem_range.mp hi)).norm).mul_growth
          (growth_score _).norm
      · intro x
        rw [← norm_iteratedFDeriv_fderiv, gradient, Real.norm_eq_abs]
        exact (norm_iteratedFDeriv_smul_le smooth score.contDiff x (n := n) (by simp)).trans
          (le_abs_self _)

def gaussian : 𝓢(Velocity,ℝ) where
  toFun := weight
  smooth' := smooth
  decay' k n := by
    obtain ⟨C,_,d⟩ := (derivatives n).bound k
    refine ⟨C, fun x => ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size x) _) (norm_nonneg _)).trans
      ((le_div_iff₀ (pow_pos (size_pos x) k)).mp (d x))

def mass : ℝ := ∫ x, weight x

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero smooth.continuous rapid.integrable
    (fun x => (pos x).le) (pos 0).ne'

/-- The probability density proportional to exp (−‖v‖²/2). -/
def law : PDF Velocity where
  val x := mass⁻¹ * weight x
  meas := measurable_const.mul smooth.continuous.measurable
  nonneg x := mul_nonneg (inv_nonneg.mpr mass_pos.le) (pos x).le
  int := rapid.integrable.const_mul _
  mass := by rw [integral_const_mul]; exact inv_mul_cancel₀ mass_pos.ne'

theorem law_dx (i : Axis) (x) : dx i law.val x = law x * (-x i) := by
  change dx i (fun v => mass⁻¹ * weight v) x = _
  rw [dx_const_mul _ _ _ (smooth.differentiable (by simp)),dx,dir,gradient]
  have u : score x (basis i) = -x i := congrArg Neg.neg (inner_basis x i)
  rw [smul_apply, u, smul_eq_mul, ← mul_assoc]
  rfl

def cap : ℝ := max 1 mass⁻¹

theorem cap_one : 1 ≤ cap := le_max_left _ _

theorem bounded (x) : law x ≤ cap :=
  (mul_le_of_le_one_right (inv_nonneg.mpr mass_pos.le)
    (show weight x ≤ 1 from Real.exp_le_one_iff.mpr (by linarith [size_pos x]))).trans
      (le_max_right _ _)

def path : C1Schwartz (fun _ => law) (fun _ _ => 0) where
  S _ := mass⁻¹ • gaussian
  D _ := 0
  value _ _ := rfl
  dot _ _ := rfl
  diff t _ := by
    rw [hasDerivAt_iff_hasFDerivAt]
    simpa using (hasFDerivAt_const (mass⁻¹ • gaussian) t)
  cont := continuousOn_const

theorem profile : Profile law.val := by
  refine (path.regular ?_ ⟨cap,cap_one,fun _ _ => ae_of_all _ bounded⟩).profile
    (show (0:ℝ) < 1 by norm_num)
  intro t _
  simpa [lOne] using (tendsto_const_nhds (x := (0:ℝ))
    (f := nhdsWithin t (Set.Ici 0)))

end KacLandau.Equilibrium
end

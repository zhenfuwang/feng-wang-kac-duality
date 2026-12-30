import KacLandau.SDEMeshLevyTimes

/-! # Quadratic expansion of the imaginary exponential -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


open Complex

def phase (x : ℝ) := Complex.exp (x * I)
def polynomial (x : ℝ) := 1 + (x:ℂ) * I - (x:ℂ)^2 / 2

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem taylor (x : ℝ) :
    ‖phase x - polynomial x‖ ≤ 4 * min 1 |x| * x ^ 2 := by
  rcases le_total |x| 1 with h | h
  · rw [min_eq_right h]
    have a := Complex.exp_bound (x := (x:ℂ) * I) (by simpa [Real.norm_eq_abs] using h)
      (show 0 < 3 by decide)
    have b : ∑ m ∈ Finset.range 3, ((x:ℂ) * I) ^ m / m.factorial = polynomial x := by
      norm_num [sum_range_succ,Nat.factorial,polynomial,mul_pow,Complex.I_sq]
      ring
    rw [b] at a
    refine a.trans ?_
    norm_num [Nat.factorial,Real.norm_eq_abs]
    conv_rhs => rw [← sq_abs x]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  rw [min_eq_left h,polynomial]
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm]
  refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  norm_num [norm_div,norm_mul,Real.norm_eq_abs]
  nlinarith [sq_abs x]

omit [MeasurableSpace Ω] in
theorem taylor_mesh (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m k : ℕ) (h : k < m+1) (q : Ω) :
    ‖phase (jump X s t m k q) - polynomial (jump X s t m k q)‖ ≤
      4 * (weight X s t m q * (jump X s t m k q)^2) := by
  refine (taylor _).trans ?_
  rw [mul_assoc]
  have a := norm_le_pi_norm (fun i : Fin (m+1) => jump X s t m i q) ⟨k,h⟩
  rw [Real.norm_eq_abs] at a
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (min_le_min le_rfl a) (sq_nonneg _)) (by norm_num)

end KacLandau.SDE.Driver.Levy
end

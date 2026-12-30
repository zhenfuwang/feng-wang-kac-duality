import KacLandau.PrintedLowerPair

/-! # The background forces a large Fisher payoff, uniformly in the convolution -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open JointFisher MaxwellMolecules

open Metric

theorem ball_positive : 0 < volume.real (ball (0:Velocity) 1) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem printed_nn_aux {χ : ℝ → ℝ} (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (p : 0 < ε) (P : PDF Velocity) (v : Velocity) :
    0 ≤ printedInitial χ P.val ε v := by
  obtain ⟨a,b⟩ := bound (ε * ‖v‖) (by positivity)
  exact mul_nonneg (add_nonneg (P.nonneg _) p.le)
    (add_nonneg (sub_nonneg.mpr b) (mul_nonneg a (Real.exp_pos _).le))

/-- Uniform in the background convolution and in the shape of the transition. -/
theorem test_mass_square :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {χ : ℝ → ℝ}, Continuous χ →
      (∀ r ∈ Icc (0:ℝ) 1, χ r = 0) → (∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1) →
      (∀ r, 2 ≤ r → χ r = 1) → ∀ P : PDF Velocity,
      ε^2 * (∫ v, printedInitial χ P.val ε v)^2 ≤
        ∫ x, prod (printedInitial χ P.val ε) x * integrand (test ε) x := by
  let G (v : Velocity) := Real.exp (-(‖v‖^2))
  have j : Integrable G := by simpa only [G,kinetic,one_mul] using gaussian_int 1 one_pos
  have n : ∀ v, 0 ≤ G v := fun _ => (Real.exp_pos _).le
  obtain ⟨C,hC⟩ := weight_compact.exists_bound_of_continuous weight_smooth.continuous
  let D := 4+C
  have r : 0 < D := add_pos_of_pos_of_nonneg (by norm_num) ((norm_nonneg _).trans (hC 0))
  have q (s : ℝ) : 4 - D ≤ weight s := by
    have z := neg_le_abs (weight s)
    rw [← Real.norm_eq_abs] at z
    unfold D
    linarith [hC s]
  have l : Tendsto (fun ε : ℝ => volume.real (ball (0:Velocity) 1) * (ε⁻¹)^2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_inv_nhdsGT_zero).const_mul_atTop ball_positive
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one), l.eventually (eventually_ge_atTop (D * (1 + ∫ v, G v)))]
    with ε he a z
  intro χ d cut bound far P
  have p : 0 < ε := he
  let f := printedInitial χ P.val ε
  let g := fun v => P v + ε * G v
  have i : Integrable f := printed_integrable d bound far P.int p
  have u : Integrable g := P.int.fun_add (j.const_mul ε)
  have v := printed_mass_lower cut bound P.nonneg p i
  have b : D * (∫ w, g w) ≤ ∫ w, f w := by
    refine le_trans ?_ (z.trans v)
    unfold g
    rw [integral_add P.int (j.const_mul ε),P.mass,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left (integral_nonneg n) a.le) _) r.le
  have away (w) (y : 2 ≤ ε * ‖w‖) : f w ≤ g w := by
    simp only [f,g,printedInitial,far _ y,sub_self,zero_add,one_mul,add_mul,G]
    exact add_le_add_left (mul_le_of_le_one_right (P.nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg _)))) _
  have nn := printed_nn_aux bound p P
  exact tail_test p.le i u nn (fun w => add_nonneg (P.nonneg _)
    (mul_nonneg p.le (n _))) away r q b

theorem test_lower_uniform :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {χ : ℝ → ℝ}, Continuous χ →
      (∀ r ∈ Icc (0:ℝ) 1, χ r = 0) → (∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1) →
      (∀ r, 2 ≤ r → χ r = 1) → ∀ P : PDF Velocity,
      volume.real (ball (0:Velocity) 1) * (∫ v, printedInitial χ P.val ε v) ≤
        ∫ x, prod (printedInitial χ P.val ε) x * integrand (test ε) x := by
  filter_upwards [self_mem_nhdsWithin,test_mass_square] with ε (p : 0 < ε) hs
  intro χ d cut bound far P
  let f := printedInitial χ P.val ε
  have i : Integrable f := printed_integrable d bound far P.int p
  have v := printed_mass_lower cut bound P.nonneg p i
  have nn := printed_nn_aux bound p P
  have b₀ : volume.real (ball (0:Velocity) 1) ≤ ε^2 * (∫ w, f w) := by
    have y := mul_le_mul_of_nonneg_left v (sq_nonneg ε)
    refine le_trans (le_of_eq ?_) y
    field_simp
  refine le_trans ?_ (hs d cut bound far P)
  change _ ≤ ε^2 * (∫ w, f w)^2
  rw [sq (∫ w, f w),← mul_assoc]
  exact mul_le_mul_of_nonneg_right b₀ (integral_nonneg nn)

theorem test_lower {χ : ℝ → ℝ} (d : Continuous χ)
    (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    (far : ∀ r, 2 ≤ r → χ r = 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ P : PDF Velocity,
      volume.real (ball (0:Velocity) 1) * (∫ v, printedInitial χ P.val ε v) ≤
        ∫ x, prod (printedInitial χ P.val ε) x * integrand (test ε) x :=
  test_lower_uniform.mono fun _ h => h d cut bound far

end KacLandau.Appendix.Printed
end

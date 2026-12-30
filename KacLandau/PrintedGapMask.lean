import KacLandau.PrintedGapProducts

/-! # Uniform cost of discarding the inner ball and the far Gaussian tail -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed.Gap

open MaxwellMolecules JointFisher

open Metric

private def G (y : Velocity) := Real.exp (-(‖y‖^2))

private theorem gauss_i : Integrable G := by
  unfold G
  simpa only [kinetic,one_mul] using gaussian_int 1 one_pos

private theorem gauss_n (y : Velocity) : 0 ≤ G y := (Real.exp_pos _).le

def maskCap (A D K : ℝ) := volume.real (closedBall (0:Velocity) (K+1)) * (A+D) +
  (A+1) * ∫ v, G v

variable {ρ ε b A D K : ℝ} {p q : Velocity → ℝ}

theorem maskCap_nn (a : 1 ≤ A) (d : 0 < D) (K : ℝ) : 0 ≤ maskCap A D K := by
  have c := zero_le_one.trans a
  exact add_nonneg (mul_nonneg measureReal_nonneg (add_nonneg c d.le))
    (mul_nonneg (by positivity) (integral_nonneg gauss_n))

private theorem scaled (a : 1 ≤ A) (e : ε ∈ Ioc (0:ℝ) 1) :
    Integrable (fun y => (A+1)*ε^4 * G (ε • y)) ∧
      (∫ y, (A+1)*ε^4 * G (ε • y)) ≤ (A+1) * (∫ y, G y) := by
  refine ⟨(gauss_i.comp_smul e.1.ne').const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume G _ (hR := e.1.le),
    show Module.finrank ℝ Velocity = 3 by simp [Velocity,Axis],smul_eq_mul,← mul_assoc]
  have t := e.1
  rw [show (A+1)*ε^4 * (ε^3)⁻¹ = (A+1)*ε by field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) e.2)
    (integral_nonneg gauss_n)

private theorem far_bound (a : 1 ≤ A) (e : ε ∈ Ioc (0:ℝ) 1) (v : b ∈ Ioc (0:ℝ) 1)
    (l : ε^2*A ≤ 1) (s : Packet ρ ε A p q) (y : Velocity) (t : 2 < ε^2 * ‖y‖) :
    full b ε p q y ≤ (A+1)*ε^4 * G (ε • y) := by
  have m : A < ‖y‖ := by
    by_contra! u
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg ε)]
  rw [full,s.away y m,zero_add,V,step_far v _ t.le,sub_self,zero_add,one_mul,
    G,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,add_mul A,one_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add_left ((s.small _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one e.1.le e.2 (by decide : 4 ≤ 8))
      (zero_le_one.trans a))) _) (Real.exp_pos _).le

theorem mask_budget (a : 1 ≤ A) (d : 0 < D) (k : 1 ≤ K)
    (e : ε ∈ Ioc (0:ℝ) 1) (v : b ∈ Ioc (0:ℝ) 1)
    (l : ε^2*A ≤ 1) (s : Packet ρ ε A p q)
    (j : Continuous (full b ε p q)) (n : ∀ x, 0 < full b ε p q x)
    (u : ∀ x, full b ε p q x ≤ p x + D*ε^4) :
    let B := fun y => full b ε p q y * (1-mask K ε y)^2
    Integrable B ∧ (∫ y, B y) ≤ maskCap A D K := by
  let L := closedBall (0:Velocity) (K+1)
  let U := L.indicator (fun _ => A+D)
  let W (y : Velocity) := (A+1)*ε^4 * G (ε • y)
  have i : Integrable U :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  obtain ⟨m,z⟩ := scaled a e
  have r := zero_le_one.trans a
  intro B
  have c : Continuous B := by
    have c₁ := (ballTest K).continuous
    have c₂ := (ballTest 2).continuous
    unfold B mask
    fun_prop
  have h (y) : ‖B y‖ ≤ U y + W y := by
    change ‖full b ε p q y * (1-mask K ε y)^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (n _).le (sq_nonneg _))]
    have w := mask_unit K ε y
    have f := mul_le_of_le_one_right (n y).le
      (pow_le_one₀ (sub_nonneg.mpr w.2) (sub_le_self _ w.1) (n := 2))
    have nn : 0 ≤ W y := mul_nonneg (by positivity) (gauss_n _)
    by_cases t : y ∈ L
    · rw [show U y = A+D from indicator_of_mem t _]
      exact f.trans ((u y).trans ((add_le_add (s.cap y)
        (mul_le_of_le_one_right d.le (pow_le_one₀ e.1.le e.2))).trans (le_add_of_nonneg_right nn)))
    rw [show U y = 0 from indicator_of_notMem t _,zero_add]
    rcases le_or_gt (ε^2 * ‖y‖) 2 with g|g
    · have w := le_of_not_ge (fun h => t (mem_closedBall_zero_iff.mpr h))
      rw [mask_one k w g,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact nn
    exact f.trans (far_bound a e v l s y g)
  have y := (i.fun_add m).mono' c.aestronglyMeasurable (ae_of_all _ h)
  refine ⟨y,(integral_mono y (i.fun_add m) (fun x => (le_abs_self _).trans (h x))).trans ?_⟩
  rw [integral_add i m,maskCap]
  unfold U L
  rw [integral_indicator measurableSet_closedBall,
    setIntegral_const,smul_eq_mul]
  exact add_le_add_right z _

end KacLandau.Appendix.Printed.Gap
end

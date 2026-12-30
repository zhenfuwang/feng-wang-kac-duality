import KacLandau.PrintedTailProfile

/-! # A common integrable majorant in the outer spatial variable -/

noncomputable section
open MeasureTheory Set Metric
namespace KacLandau.Appendix.Printed.Tail

private def unitArea := volume.real (ball (0:Velocity) 1)

private theorem unit_nn : 0 ≤ unitArea := measureReal_nonneg

private theorem disk_int (R : ℝ) : Integrable (disk R) :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

private theorem area {R : ℝ} (a : 0 ≤ R) : (∫ x, disk R x) = R^3 * unitArea := by
  rw [disk,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,Measure.addHaar_real_closedBall _ _ a,
    show Module.finrank ℝ Velocity = 3 by simp [Velocity,Axis]]
  rfl

theorem layer_int (b : ℝ) : Integrable (layer b) :=
  (disk_int 3).add (((disk_int _).sub (disk_int _)).const_mul _)

theorem layer_bound {b : ℝ} (h : b ∈ Ioc (0:ℝ) (1/2)) :
    (∫ x, layer b x) ≤ 34 * unitArea := by
  have p := h.1
  have u : b^2 ≤ 1 := pow_le_one₀ p.le (by linarith [h.2])
  have j : Integrable (fun x => disk (1+b^2) x - disk 1 x) := (disk_int _).sub (disk_int _)
  unfold layer
  rw [integral_add (disk_int 3) (j.const_mul _),
    integral_const_mul,integral_sub (disk_int _) (disk_int _),area (by norm_num),
    area (by positivity),area (by norm_num)]
  have v : (1+b^2)^3 - 1 ≤ 7*b^2 := by
    have i := pow_le_of_le_one (sq_nonneg b) u (by decide : (2:ℕ) ≠ 0)
    have j := pow_le_of_le_one (sq_nonneg b) u (by decide : (3:ℕ) ≠ 0)
    linarith
  have e : (b^2)⁻¹*((1+b^2)^3-1) ≤ 7 := (inv_mul_le_iff₀ (pow_pos p 2)).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_right e unit_nn]

def envelope (b : ℝ) (x : Velocity) :=
  layer b x + Real.exp (-(1/2 * kinetic x))

theorem envelope_nn (b : ℝ) (x : Velocity) : 0 ≤ envelope b x :=
  add_nonneg (layer_nn _ _) (Real.exp_pos _).le

private theorem envelope_int (b : ℝ) : Integrable (envelope b) :=
  (layer_int b).add (gaussian_int (1/2) (by norm_num))

theorem scaled_envelope :
    ∃ J : ℝ, 0 < J ∧ ∀ b ∈ Ioc (0:ℝ) (1/2), ∀ ε > (0:ℝ),
      Integrable (fun x => envelope b (ε^2 • x)) ∧
      (∫ x, envelope b (ε^2 • x)) ≤ J * (ε^6)⁻¹ := by
  let G := ∫ x, Real.exp (-(1/2 * kinetic x))
  have m : 0 ≤ G := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨34*unitArea+G+1,by have := unit_nn; positivity,fun b h ε p =>
    ⟨(envelope_int b).comp_smul (pow_ne_zero 2 p.ne'),?_⟩⟩
  rw [Measure.integral_comp_smul_of_nonneg volume (envelope b) _ (hR := sq_nonneg ε),
    show Module.finrank ℝ Velocity = 3 by simp [Velocity,Axis],← pow_mul,smul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold envelope
  rw [integral_add (layer_int b) (gaussian_int (1/2) (by norm_num))]
  exact (add_le_add_left (layer_bound h) G).trans (le_add_of_nonneg_right zero_le_one)

end KacLandau.Appendix.Printed.Tail
end

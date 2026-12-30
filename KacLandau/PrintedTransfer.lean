import KacLandau.PrintedTransferBasic

/-! # Exact transfer of Fisher growth to physical time -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed
open Barrier HardScale

variable {γ ε b t : ℝ} {χ : ℝ → ℝ} {F G : Path}

/-- Normalization does not depend on the time slice. -/
def Flow.pdf (f : Flow γ ε χ F) (s : ℝ) : PDF Plane where
  val x := (∫ y, F 0 y)⁻¹ * F (max s 0) x
  meas := measurable_const.mul (f.smooth _ (le_max_right s 0)).continuous.measurable
  nonneg x := mul_nonneg (inv_nonneg.mpr f.pos.le) (f.nn _ _)
  int := (f.int _).const_mul _
  mass := by rw [integral_const_mul,f.mass (max s 0),inv_mul_cancel₀ f.pos.ne']

theorem Flow.raw_eq (f : Flow γ ε χ F) (s : ℝ) (a : 0 ≤ s) :
    F s = fun x => (∫ y, F 0 y) * f.pdf s x := by
  funext x
  simp only [Flow.pdf,max_eq_left a,mul_inv_cancel_left₀ f.pos.ne']

theorem Flow.pdf_smooth (f : Flow γ ε χ F) (a : 0 ≤ t) :
    ContDiff ℝ ∞ (f.pdf t).val :=
  by
    simp only [Flow.pdf,max_eq_left a]
    exact contDiff_const.mul (f.smooth _ a)

theorem Flow.raw_eq_joint (f : Flow γ ε χ F) (a : 0 ≤ t) :
    rawFisher (F t) = ENNReal.ofReal (∫ y, F 0 y) * (f.pdf t).jointFisher := by
  nth_rw 1 [f.raw_eq t a]
  rw [rawFisher_mul f.pos ((f.pdf_smooth a).of_le (by simp)),
    rawFisher_pdf ((f.pdf_smooth a).of_le (by simp))]

theorem Flow.zoom_fisher (f : Flow γ ε χ F) (a : 0 ≤ t) {r : ℝ} (p : 0 < r) :
    rawFisher (zoom r F t) = ENNReal.ofReal (r^2) * rawFisher (F (r^3*t)) := by
  have u := mul_nonneg (pow_pos p 3).le a
  let U := f.pdf (r^3*t)
  let Q := dilate (inv_pos.mpr p) U
  have k : ContDiff ℝ ∞ Q.val := dilate_smooth _ (f.pdf_smooth u)
  have z : zoom r F t = fun x => (∫ y, F 0 y) * Q x := by
    funext x
    dsimp only [zoom,Q]
    rw [dilate_apply,show Module.finrank ℝ Plane = 6 by
      simp [Plane,Config,Velocity,Axis,Module.finrank_pi_fintype],inv_pow,inv_inv,inv_inv,
      mul_left_comm]
    rw [congrFun (f.raw_eq (r^3*t) u) (r • x)]
  rw [z,rawFisher_mul f.pos (k.of_le (by simp)),rawFisher_pdf (k.of_le (by simp)),
    f.raw_eq_joint u]
  unfold Q
  rw [dilate_fisher,inv_inv,mul_left_comm]

theorem transfer_increase (h : b ∈ Ioc (0:ℝ) 1) (u : Scaled b G)
    (f : Flow (-3) (b^6) (step b) F)
    (init : ∀ x, G 0 x = (b^6)^6 * F 0 ((b^6) • x)) (t0 : 0 < t)
    (inc : rawFisher (G 0) < rawFisher (G t)) :
    rawFisher (F 0) < rawFisher (F ((b^6)^3*t)) := by
  have p := pow_pos h.1 6
  have a : G 0 = zoom (b^6) F 0 := by
    funext x
    rw [zoom,mul_zero,init]
  have y : G t = zoom (b^6) F t :=
    (u.classical t).unique (zoom_classical h.1 f t) (sq_nonneg _)
      (fun _ => (step_unit h _).1) a (right_mem_Icc.mpr t0.le)
  rw [a,y,f.zoom_fisher le_rfl p,f.zoom_fisher t0.le p,mul_zero] at inc
  exact lt_of_not_ge fun r => inc.not_ge (mul_le_mul_right r _)

end KacLandau.Appendix.Printed
end

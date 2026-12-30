import KacLandau.PrintedCorePower

/-! # One fixed radial mollifier with a high power at the support boundary -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

open HardScale

structure Kernel (η : PDF Velocity) (C : ℝ) : Prop where
  large : 2 ≤ C
  smooth : ContDiff ℝ ∞ η.val
  compact : HasCompactSupport η.val
  small : ∀ v, η v ≠ 0 → ‖v‖ < 1/64
  radial : ∀ v w, ‖v‖ = ‖w‖ → η v = η w
  pos : 0 < η 0
  cap : ∀ x, η x ≤ C
  slope : ∀ i x, |dx i η.val x| ≤ C
  rel : ∀ l : List Axis, l.length ≤ 4 → ∀ ρ : ℝ, 0 ≤ ρ → ∀ x,
    ρ^l.length * |D l η.val x| ≤ C * (η x + ρ^288)

private theorem normalized_bounds {f : Velocity → ℝ} (d : ContDiff ℝ ∞ f)
    (k : HasCompactSupport f) (n : ∀ x, 0 ≤ f x) {a : ℝ} (p : 0 < a) :
    ∃ C ≥ 1, ∀ l : List Axis, l.length ≤ 4 → ∀ ρ : ℝ, 0 ≤ ρ → ∀ x,
      ρ^l.length * |D l (fun y => a * f y^288) x| ≤ C * (a * f x^288 + ρ^288) := by
  obtain ⟨C,b,t⟩ := power_bounds d k n 288
  have c : 0 < C := zero_lt_one.trans_le b
  refine ⟨C + a * C,le_add_of_le_of_nonneg b (by positivity),fun l r ρ u x => ?_⟩
  rw [D_scale a (d.pow 288) l,abs_mul,abs_of_pos p,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (t l (by omega) ρ u x) p.le).trans ?_
  have v := pow_nonneg (n x) 288
  have w := pow_nonneg u 288
  linarith only [mul_nonneg c.le w,mul_nonneg (mul_nonneg (sq_nonneg a) c.le) v]

private theorem promote (η : PDF Velocity) (d : ContDiff ℝ ∞ η.val)
    (k : HasCompactSupport η.val) (s : ∀ v, η v ≠ 0 → ‖v‖ < 1/64)
    (r : ∀ v w, ‖v‖ = ‖w‖ → η v = η w) (p : 0 < η 0)
    (h : ∃ C ≥ 1, ∀ l : List Axis, l.length ≤ 4 → ∀ ρ : ℝ, 0 ≤ ρ → ∀ x,
      ρ^l.length * |D l η.val x| ≤ C * (η x + ρ^288)) :
    ∃ C, Kernel η C := by
  obtain ⟨C,b,t⟩ := h
  obtain ⟨M,m⟩ := k.exists_bound_of_continuous d.continuous
  have c := zero_lt_one.trans_le b
  have u (x) : η x ≤ M := (le_abs_self _).trans (m x)
  let B := max 2 (max M (max C (C * (M+1))))
  have l : C ≤ B := le_sup_of_le_right (le_sup_of_le_right (le_max_left _ _))
  have j : C * (M+1) ≤ B := le_sup_of_le_right (le_sup_of_le_right (le_max_right _ _))
  refine ⟨B,le_max_left _ _,d,k,s,r,p,fun x => (u x).trans
      (le_sup_of_le_right (le_max_left _ _)),?_,?_⟩
  · intro i x
    have a := t [i] (by simp) 1 zero_le_one x
    simp only [one_pow,one_mul] at a
    exact a.trans ((mul_le_mul_of_nonneg_left (add_le_add_left (u x) _) c.le).trans j)
  intro q z ρ w x
  exact (t q z ρ w x).trans
    (mul_le_mul_of_nonneg_right l (add_nonneg (η.nonneg _) (pow_nonneg w _)))

/-- A normalized power of a fixed narrow bump. No part of this kernel depends
on the viscosity or on the scale of the energy correction. -/
theorem kernel_exists : ∃ (η : PDF Velocity) (C : ℝ), Kernel η C := by
  let a : ℝ := 1/64
  have p : 0 < a := by norm_num [a]
  let f := dilate p eta
  have d := dilate_smooth p eta_smooth
  have k := dilate_compact p eta_compact
  have s : Function.support f.val = Metric.ball 0 a := eta_scale_support p
  have pos : f 0 ≠ 0 := by
    rw [← Function.mem_support,s]
    exact Metric.mem_ball_self p
  let z := ∫ v, f v ^ 288
  have u : HasCompactSupport (fun v => f v ^ 288) :=
    k.comp_left (g := fun r : ℝ => r^288) (by simp)
  have i := (d.continuous.pow 288).integrable_of_hasCompactSupport (μ := volume) u
  have j : 0 < z := integral_pos_of_integrable_nonneg_nonzero (d.continuous.pow 288)
    i (fun v => pow_nonneg (f.nonneg v) _) (pow_ne_zero _ pos)
  let η : PDF Velocity :=
    ⟨fun v => z⁻¹ * f v ^ 288,measurable_const.mul (d.continuous.pow 288).measurable,
      fun v => mul_nonneg (inv_pos.mpr j).le (pow_nonneg (f.nonneg v) _),i.const_mul _,
      by rw [integral_const_mul]; exact inv_mul_cancel₀ j.ne'⟩
  refine ⟨η,promote η (contDiff_const.mul (d.pow 288)) u.mul_left ?_ ?_ ?_
    (normalized_bounds d k f.nonneg (inv_pos.mpr j))⟩
  · intro v e
    have b : v ∈ Function.support f.val := by
      intro y
      apply e
      change z⁻¹ * f v ^ 288 = 0
      simp [y]
    rw [s,mem_ball_zero_iff] at b
    exact b
  · intro v w e
    have y : f v = f w := by
      unfold f
      rw [eta_scale,eta_scale,eta_radial (x := a⁻¹ • v) (y := a⁻¹ • w)
        (by rw [norm_smul,norm_smul,e])]
    change z⁻¹ * f v ^ 288 = z⁻¹ * f w ^ 288
    rw [y]
  exact mul_pos (inv_pos.mpr j) (pow_pos (lt_of_le_of_ne (f.nonneg _) pos.symm) _)

end KacLandau.Appendix.Printed.Core
end

import KacLandau.PrintedTailBasic

/-! # Uniform control of the two transition regions

The first step has slope of order 1/b on an annulus of width b².
The square in the second ramp controls the quotient by the
complementary profile even at the end of the transition.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed.Tail

variable {b r : ℝ}

def disk (R : ℝ) : Velocity → ℝ := (ball (0 : Velocity) R).indicator (fun _ => (1:ℝ))

theorem disk_in {R : ℝ} {x : Velocity} (h : ‖x‖ < R) : disk R x = 1 :=
  indicator_of_mem (mem_ball_zero_iff.mpr h) _

theorem disk_out {R : ℝ} {x : Velocity} (h : R ≤ ‖x‖) : disk R x = 0 :=
  indicator_of_notMem (fun c => h.not_gt (mem_ball_zero_iff.mp c)) _

theorem disk_nn (R : ℝ) (x : Velocity) : 0 ≤ disk R x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

def layer (b : ℝ) (x : Velocity) :=
  disk 3 x + (b^2)⁻¹ * (disk (1+b^2) x - disk 1 x)

theorem layer_bulk (b : ℝ) (x : Velocity) : disk 3 x ≤ layer b x := by
  refine le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))
  by_cases h : ‖x‖ < 1
  · rw [disk_in h,disk_in (h.trans_le (le_add_of_nonneg_right (sq_nonneg _)))]
  rw [disk_out (not_lt.mp h)]
  exact disk_nn _ _

theorem layer_nn (b : ℝ) (x : Velocity) : 0 ≤ layer b x :=
  (disk_nn 3 x).trans (layer_bulk b x)

private theorem ramp_control :
    ∃ D : ℝ, 0 < D ∧ ∀ r, (deriv ramp r)^2 ≤ D * (1 - ramp r) := by
  have k : HasCompactSupport (deriv Real.smoothTransition) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
    intro x hx
    rcases lt_or_ge x 0 with t|t
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds t).mono fun _ i => Real.smoothTransition.zero_of_nonpos (le_of_lt i)
      rw [e.deriv_eq,deriv_const]
    have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds (show 1 < x by exact lt_of_not_ge fun u => hx ⟨t,u⟩)).mono
        fun _ i => Real.smoothTransition.one_of_one_le (le_of_lt i)
    rw [e.deriv_eq,deriv_const]
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B,h⟩ := k.exists_bound_of_continuous
    (sm.continuous_deriv (by simp))
  refine ⟨4*B^2+1,by positivity,fun r => ?_⟩
  have d := (sm.differentiable (by simp) r).hasDerivAt
  have w : (deriv Real.smoothTransition r)^2 ≤ B^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h r) 2
  have m := (((d.const_sub 1).pow 2).const_sub 1).deriv
  change deriv ramp r = _ at m
  rw [m,ramp]
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one]
  nlinarith only [mul_nonneg (show 0 ≤ 4*B^2+1-4*(deriv Real.smoothTransition r)^2 by linarith)
    (sq_nonneg (1-Real.smoothTransition r))]

private theorem small_slope (b r : ℝ) (l : r < 3/2) :
    deriv (step b) r = b * (deriv ramp (8*(r-1)/b^2) * (8/b^2)) := by
  have e : step b =ᶠ[𝓝 r] fun t => b * ramp (8*(t-1)/b^2) := by
    filter_upwards [gt_mem_nhds l] with t ht
    simp only [step,ramp_zero (show 2*t-3 ≤ 0 by linarith),mul_zero,add_zero]
  rw [e.deriv_eq]
  have f := (((hasDerivAt_id' r).sub_const 1).const_mul 8).div_const (b^2)
  have g := (ramp_smooth.differentiable (by simp) (8*(r-1)/b^2)).hasDerivAt
  simpa only [mul_one, Function.comp_apply] using ((g.comp r f).const_mul b).deriv

private theorem big_slope (p : 0 < b) (l : 1+b^2 ≤ r) :
    step b r = b + (1-b)*ramp (2*r-3) ∧
    deriv (step b) r = (1-b) * (deriv ramp (2*r-3) * 2) := by
  have e : step b =ᶠ[𝓝 r] fun t => b + (1-b)*ramp (2*t-3) := by
    filter_upwards [lt_mem_nhds (show 1+b^2/8 < r by nlinarith)] with t ht
    rw [step,ramp_one ((one_le_div (pow_pos p 2)).mpr (by linarith)),mul_one]
  refine ⟨e.self_of_nhds,?_⟩
  rw [e.deriv_eq]
  have f := ((hasDerivAt_id' r).const_mul 2).sub_const 3
  have g := (ramp_smooth.differentiable (by simp) (2*r-3)).hasDerivAt
  simpa only [mul_one, Function.comp_apply] using (((g.comp r f).const_mul (1-b)).const_add b).deriv

theorem step_control : ∃ K : ℝ, 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) (1/2), ∀ x : Velocity,
    (deriv (step b) ‖x‖)^2 ≤ K * layer b x * (1-step b ‖x‖) := by
  obtain ⟨D,d,u⟩ := ramp_control
  refine ⟨128*D,by positivity,fun b hb x => ?_⟩
  have p := hb.1
  have s := hb.2
  have q : b ∈ Ioc (0:ℝ) 1 := ⟨p,by linarith⟩
  have z := sub_nonneg.mpr (step_unit q ‖x‖).2
  have h := layer_nn b x
  have nn : 0 ≤ 128*D*layer b x*(1-step b ‖x‖) := by positivity
  rcases lt_or_ge ‖x‖ 1 with a|a
  · have e : step b =ᶠ[𝓝 ‖x‖] fun _ => 0 :=
      (gt_mem_nhds a).mono fun _ i => step_zero _ _ (le_of_lt i)
    rw [e.deriv_eq,deriv_const,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact nn
  rcases lt_or_ge ‖x‖ 3 with l|l
  case inr =>
    have e : step b =ᶠ[𝓝 ‖x‖] fun _ => 1 :=
      (lt_mem_nhds (show 2 < ‖x‖ by linarith)).mono fun _ i => step_far q _ (le_of_lt i)
    rw [e.deriv_eq,deriv_const,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact nn
  have m : 1 ≤ layer b x := (disk_in l).symm.le.trans (layer_bulk b x)
  rcases lt_or_ge ‖x‖ (1+b^2) with t|t
  · have y : ‖x‖ < 3/2 := by nlinarith
    have c : 1/2 ≤ 1 - step b ‖x‖ := by
      rw [step,ramp_zero (show 2 * ‖x‖ - 3 ≤ 0 by linarith),mul_zero,add_zero]
      linarith [mul_le_of_le_one_right p.le (ramp_unit (8*(‖x‖-1)/b^2)).2]
    have j : (b^2)⁻¹ ≤ layer b x := by
      rw [layer,disk_in t,disk_out a,sub_zero,mul_one]
      exact le_add_of_nonneg_left (disk_nn _ _)
    rw [small_slope b _ y]
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 128*D))
      c (by norm_num) (by positivity))
    have e := u (8*(‖x‖-1)/b^2)
    have k := (ramp_unit (8*(‖x‖-1)/b^2)).1
    field_simp
    nlinarith
  obtain ⟨e,g⟩ := big_slope p t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 128*D)) z)
  rw [g,e,mul_pow,mul_pow]
  have y := mul_le_mul_of_nonneg_left (u (2*‖x‖-3)) (sq_nonneg (1-b))
  have c := mul_le_mul_of_nonneg_right (pow_le_of_le_one (sub_nonneg.mpr q.2)
    (sub_le_self _ p.le) (by decide : (2:ℕ) ≠ 0))
    (mul_nonneg d.le (sub_nonneg.mpr (ramp_unit (2*‖x‖-3)).2))
  nlinarith only [y,c,mul_nonneg (sub_nonneg.mpr q.2)
    (mul_nonneg d.le (sub_nonneg.mpr (ramp_unit (2*‖x‖-3)).2))]

end KacLandau.Appendix.Printed.Tail
end

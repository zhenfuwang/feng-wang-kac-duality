import KacLandau.UniformTransport

/-! # A uniform second moment for the one-particle log density -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau

theorem log_square_est {x M W : ℝ} (h : 0 ≤ x) (u : x ≤ M) :
    x * (log x)^2 ≤ x * (log M)^2 + 2 * (x * W^2) + 4 * exp (-W) := by
  rcases h.eq_or_lt with e|p
  · subst x
    simp [le_of_lt (exp_pos _)]
  rcases le_total 1 x with a|a
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg a) (log_le_log p u) 2) h).trans
      (by linarith only [mul_nonneg h (sq_nonneg W),exp_pos (-W)])
  rcases le_total (-W) (log x) with b|b
  · have k := pow_le_pow_left₀ (neg_nonneg.mpr (log_nonpos h a)) (neg_le.mp b) 2
    rw [neg_sq] at k
    linarith only [mul_le_mul_of_nonneg_left k h,mul_nonneg h (sq_nonneg W),
      mul_nonneg h (sq_nonneg (log M)),exp_pos (-W)]
  let r := -W - log x
  have q : 0 ≤ r := sub_nonneg.mpr b
  have e : x * exp r = exp (-W) := by
    rw [show r = -W - log x from rfl,exp_sub,exp_log p,mul_div_cancel₀ _ p.ne']
  have k : r^2 ≤ 2 * exp r := by linarith only [quadratic_le_exp_of_nonneg q,q]
  have z : (log x)^2 ≤ 2*(W^2 + r^2) := by
    rw [show log x = -W - r from by unfold r; ring]
    simpa only [neg_sq] using sq_diff (-W) r
  linarith only [e,mul_le_mul_of_nonneg_left k h,mul_le_mul_of_nonneg_left z h,
    mul_nonneg h (sq_nonneg (log M))]

def logBound (M N : ℝ) := (log M)^2 + 2*N + 4 * ∫ v, exp (-kinetic v)

variable {γ M N : ℝ} {f : PDF Velocity}

theorem Slice.log_sq (s : Slice γ M N f) :
    Integrable (fun v => log (f v) ^ 2) f.prob ∧
      (∫ v, log (f v) ^ 2 ∂f.prob) ≤ logBound M N := by
  have g : Integrable (fun v => exp (-kinetic v)) := by simpa using gaussian_int 1 one_pos
  have i := f.int.mul_const ((log M)^2)
  have j := (f.expect_int.mp s.fourth.1).const_mul 2
  have l := (i.fun_add j).fun_add (g.const_mul 4)
  have k := s.cap.mono fun v hv => log_square_est (W := kinetic v) (f.nonneg v) hv
  have a := l.mono_nonneg (f.meas.mul (f.meas.log.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (f.nonneg x) (sq_nonneg _)) k
  refine ⟨f.expect_int.mpr a,?_⟩
  rw [f.expect]
  refine (integral_mono_ae a l k).trans ?_
  rw [integral_add (i.fun_add j) (g.const_mul 4),integral_add i j,
    integral_mul_const,f.mass,one_mul,integral_const_mul,integral_const_mul,← f.expect]
  unfold logBound
  linarith only [s.fourth.2]

theorem Slice.entropy_bound (s : Slice γ M N f) (e : NormalEnergy f) :
    |f.entropy| ≤ √(logBound M N) := by
  rw [f.entropy_eq]
  exact abs_integral_le_integral_abs.trans
    ((integral_abs_le_sqrt (e.log_int s.one s.cap) s.log_sq.1).trans (sqrt_le_sqrt s.log_sq.2))

theorem Slice.deviation (s : Slice γ M N f) (e : NormalEnergy f) (n : ℕ) (p : 0 < n) :
    (f.tensor n).deviation n f.entropy ≤ √(logBound M N / n) := by
  let g := fun x => log (f x) - f.entropy
  have m := e.log_int s.one s.cap
  have a : Integrable g f.prob := m.sub' (integrable_const _)
  have b : (fun x => g x ^ 2) = fun x =>
      log (f x)^2 - 2 * f.entropy * log (f x) + f.entropy^2 := by
    funext x
    unfold g
    ring
  have i := m.const_mul (2 * f.entropy)
  have j : Integrable (fun x => g x ^ 2) f.prob := by
    rw [b]
    exact (s.log_sq.1.sub' i).fun_add (integrable_const _)
  have z : ∫ x, g x ∂f.prob = 0 := by
    unfold g
    rw [integral_sub m (integrable_const _),← f.entropy_eq]
    simp
  have y : (∫ x, g x^2 ∂f.prob) ≤ logBound M N := by
    rw [show (fun x => g x ^ 2) = _ from b,integral_add (s.log_sq.1.sub' i)
      (integrable_const _),integral_sub s.log_sq.1 i,integral_const_mul,← f.entropy_eq]
    simp only [integral_const,probReal_univ,one_smul]
    linarith only [s.log_sq.2,sq_nonneg f.entropy]
  refine le_trans (le_of_eq ?_) ((empirical_abs a j z n).trans
    (sqrt_le_sqrt (div_le_div_of_nonneg_right y (Nat.cast_nonneg _))))
  rw [PDF.deviation,PDF.prob_tensor]
  refine integral_congr_ae ((f.tensor_log n).mono fun x hx => ?_)
  dsimp only
  rw [hx]
  unfold g
  rw [empirical_sub,empirical_const _ p]
  rfl

end KacLandau
end

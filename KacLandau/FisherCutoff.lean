import KacLandau.AppendixInitialLimit
import KacLandau.Trace

/-!
# Testing the logarithmic derivative hypothesis in Appendix A

The obstruction holds even if the ratio is tested only at positive
values of the radial diffusion coefficient.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier
variable {ε γ C : ℝ}

/-- Cross-multiplied radial slope condition, imposed only where the ratio exists. -/
def SlopeBound (C : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ r, 0 < r → 0 < A r → r * |deriv A r| ≤ C * A r

theorem slope_propagates_zero {A : ℝ → ℝ} (e : 0 < ε)
    (d : ∀ r, 0 < r → DifferentiableAt ℝ A r)
    (p : ∀ r, 0 < r → 0 ≤ A r) (z : A ε = 0) (s : SlopeBound C A)
    {R : ℝ} (l : ε ≤ R) : A R = 0 := by
  let g := fun x => A (ε + x)
  have dg (x : ℝ) (h : 0 ≤ x) : HasDerivAt g (deriv A (ε+x)) x :=
    (d _ (by linarith : 0 < ε+x)).hasDerivAt.comp_const_add ε
  have u : g (R-ε) ≤ Real.exp (C/ε*(R-ε)) * g 0 := by
    refine exp_bound (sub_nonneg.mpr l)
      (fun x hx => (dg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (dg x hx.1.le).differentiableAt) ?_
    intro x hx
    rw [(dg x hx.1.le).deriv]
    have a := hx.1
    have b : 0 < ε+x := by linarith
    change _ ≤ C / ε * A (ε+x)
    rcases (p _ b).eq_or_lt with y|y
    · have m : IsLocalMin A (ε+x) := by
        filter_upwards [lt_mem_nhds b] with t ht
        exact y.ge.trans (p t ht)
      rw [m.deriv_eq_zero,← y,mul_zero]
    · rw [div_mul_eq_mul_div,le_div_iff₀ e,mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) e.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith : ε ≤ ε+x) (abs_nonneg _)).trans (s _ b y))
  simpa only [g,add_sub_cancel,add_zero,z,mul_zero] using
    le_antisymm u (by simp only [g,add_zero,z,mul_zero]; exact p _ (by linarith))

theorem cutoff_slope_impossible {χ : ℝ → ℝ} (q : Truncation χ)
    (sm : Differentiable ℝ χ) (z : χ 1 = 0) (e : 0 < ε) (k C : ℝ) :
    ¬ SlopeBound C (fun r => r ^ k * χ (r/ε)) := by
  intro b
  have d (r : ℝ) (h : 0 < r) :
      DifferentiableAt ℝ (fun t => t ^ k * χ (t/ε)) r :=
    (differentiableAt_id.rpow_const (Or.inl h.ne')).mul
      ((sm _).comp r (differentiableAt_id.div_const ε))
  have x := slope_propagates_zero e d
    (fun r h => mul_nonneg (Real.rpow_nonneg h.le k) (q.unit _).1)
    (by rw [div_self e.ne',z,mul_zero]) b (by linarith : ε ≤ 2*ε)
  rw [mul_div_cancel_right₀ _ e.ne',q.far 2 le_rfl,mul_one] at x
  exact (Real.rpow_pos_of_pos (by positivity : 0 < 2*ε) k).ne' x

theorem profile_slope_impossible (e : 0 < ε) (γ : ℝ) :
    ¬ SlopeBound (Real.sqrt 22) (fun r => r ^ (γ+2) * cutoffProfile (r/ε)) :=
  cutoff_slope_impossible profile_truncation (profile_smooth.differentiable (by simp))
    (profile_zero _ le_rfl) e _ _

end KacLandau.Appendix
end

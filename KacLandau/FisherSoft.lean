import KacLandau.FisherCutoff
import KacLandau.SmoothKernel

/-! # A positive radial regularization and the Fisher slope test

This uses the same squared-radius shift as regA. It is not a
truncation in the sense of Barrier.Truncation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier
variable {ε γ C : ℝ}

def softRadial (γ ε r : ℝ) := r^2 * (r^2 + ε)^(γ/2)

theorem soft_smooth (e : 0 < ε) (γ : ℝ) : ContDiff ℝ ∞ (softRadial γ ε) := by
  unfold softRadial
  exact (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x^2)).mul
    (ContDiff.rpow_const_of_ne (by fun_prop) (fun x => by positivity))

theorem soft_slope_formula (e : 0 < ε) (γ r : ℝ) :
    r * deriv (softRadial γ ε) r = (2 + γ * (r^2 / (r^2+ε))) * softRadial γ ε r := by
  have q := (hasDerivAt_id' r).pow 2
  have h : 0 < r^2 + ε := by positivity
  have b := q.mul ((q.add_const ε).rpow_const (p := γ/2) (Or.inl h.ne'))
  rw [show deriv (softRadial γ ε) r = _ from b.deriv]
  simp only [Pi.pow_apply,softRadial, Real.rpow_sub_one h.ne',Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

theorem soft_slope (e : 0 < ε) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    SlopeBound (Real.sqrt 22) (softRadial γ ε) := by
  intro r h p
  have b : 0 ≤ r^2 / (r^2+ε) := by positivity
  have a : r^2 / (r^2+ε) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have k : |2 + γ * (r^2 / (r^2+ε))| ≤ (3:ℝ) :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have y : (3:ℝ) ≤ Real.sqrt 22 := by norm_num [Real.le_sqrt]
  rw [show r * |deriv (softRadial γ ε) r| = |r * deriv (softRadial γ ε) r| by rw [abs_mul,abs_of_pos h],soft_slope_formula e,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_right (k.trans y) p.le

theorem soft_limit (γ : ℝ) {r : ℝ} (h : 0 < r) :
    Tendsto (fun ε => softRadial γ ε r) (𝓝 0) (𝓝 (r^(γ+2))) := by
  have a : ContinuousAt (fun ε => softRadial γ ε r) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by simp [h.ne'])))
  have z : softRadial γ 0 r = r^(γ+2) := by
    rw [softRadial,add_zero,← Real.rpow_natCast_mul h.le, Real.rpow_add h]
    norm_num [mul_div_cancel₀,mul_comm]
  exact z ▸ a.tendsto

end KacLandau.Appendix
end

import KacLandau.PrintedTransfer
import KacLandau.EntropyBalanceGaussian

/-! # Gaussian comparison with the variance in the displayed formula -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Barrier.Entropy

variable {γ ε c : ℝ} {χ : ℝ → ℝ} {F : Path}

private theorem half_variance (γ C T : ℝ) (χ : ℝ → ℝ) (hε : 0 < ε) :
    ClassicalSolution γ ε χ T (fun s => (gaussian C (1/2 + 2*ε*s) : Plane → ℝ)) := by
  have h (s : ℝ) (hs : 0 ≤ s) : 1/2 ≤ 1/2 + 2*ε*s := le_add_of_nonneg_right (by positivity)
  have p (s : ℝ) (hs : 0 ≤ s) := (by norm_num : (0:ℝ) < 1/2).trans_le (h s hs)
  let d : ℝ := -(3 * (2:ℕ) / 2)
  refine ⟨?_,⟨|C| * exp (d * log (1/2)),fun s hs x => ?_⟩,fun _ _ => gaussian_smooth _ _,?_⟩
  · have j : ContinuousOn (fun z : ℝ × Plane => 1/2 + 2*ε*z.1) (Icc 0 T ×ˢ univ) := by fun_prop
    exact (Real.continuous_exp.comp_continuousOn (((j.log (fun z hz => (p z.1 hz.1.1).ne')).const_mul d).sub
      ((energy_cont.comp continuous_snd).continuousOn.div₀ (j.const_mul 2)
        (fun z hz => (mul_pos (by norm_num) (p z.1 hz.1.1)).ne')))).const_mul _
  · rw [gaussian,abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
    exact (sub_le_self _ (div_nonneg (energy_nn x) (mul_nonneg (by norm_num)
      (p s hs.1).le))).trans (mul_le_mul_of_nonpos_left
        (Real.log_le_log (by norm_num) (h s hs.1)) (by norm_num))
  intro s hs x
  rw [gaussian_generator]
  have b : HasDerivAt (fun u : ℝ => 1/2 + 2*ε*u) (2*ε) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2*ε)).const_add (1/2)
  have z := p s hs.1.le
  have w := (hasDerivAt_const s (energy x)).div (b.const_mul 2)
    (mul_pos (by norm_num) z).ne'
  convert! ((((b.log z.ne').const_mul d).sub w).exp.const_mul C) using 1
  simp only [gaussian,Pi.sub_apply,Pi.div_apply,d]
  field_simp
  ring

private def amplitude (c : ℝ) := c / exp (-(3 * (2:ℕ) / 2) * log (1/2))

private theorem half_initial (c : ℝ) (x : Plane) :
    gaussian (amplitude c) (1/2) x = c * exp (-energy x) := by
  rw [gaussian,sub_eq_add_neg,exp_add,← mul_assoc,amplitude,div_mul_cancel₀ _ (exp_pos _).ne']
  norm_num

theorem flow_positive (f : Flow γ ε χ F) (e : 0 < ε) (n : ∀ r, 0 ≤ χ r)
    (a : 0 < c) (l : ∀ x, c * Real.exp (-energy x) ≤ F 0 x) :
    ∀ t ≥ 0, ∀ x, 0 < F t x := by
  intro t ht x
  have v := half_variance γ (amplitude c) t χ e
  have y := v.comparison (f.classical t) e.le n
    (fun z => by rw [mul_zero,add_zero,half_initial]; exact l z) (right_mem_Icc.mpr ht) x
  exact (mul_pos (div_pos a (exp_pos _)) (exp_pos _)).trans_le y

theorem flow_energy (f : Flow γ ε χ F) (m : 0 < c)
    (u : ∀ x, F 0 x ≤ c * exp (-energy x)) :
    Integrable (fun x => F 0 x * energy x) := by
  have i := (PDF.tensor_exp (gaussian_int (1/2) (by norm_num)) le_rfl 2).1
  refine (i.const_mul (2*c)).mono_nonneg
    (((f.smooth 0 le_rfl).continuous.mul energy_cont).aestronglyMeasurable)
    (ae_of_all _ fun x => mul_nonneg (f.nn 0 x) (energy_nn x)) (ae_of_all _ fun x => ?_)
  have w : energy x ≤ 2 * exp (energy x / 2) := by linarith [add_one_le_exp (energy x / 2)]
  refine (mul_le_mul (u x) w (energy_nn _) (by positivity)).trans_eq ?_
  change _ = 2 * c * exp (-(1/2 * energy x))
  rw [show -(1/2 * energy x) = -energy x + energy x/2 by ring,exp_add]
  ring

end KacLandau.Appendix.Printed
end

import KacLandau.JointFullSoft
import KacLandau.ParabolicProduct

/-! # The smoothed radial frequency on each collision pair -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


def ratio (ε x : ℝ) := (x^2 + ε^2)/(1+ε^2*x^2)

theorem at_distance (γ : ℝ) (e : 0 < ε) (x : ℝ) :
    soft γ ε (x/ε) = ratio ε x ^ (γ/2) := by
  unfold soft ratio
  rw [show ε^2 * (x/ε)^2 = x^2 by field_simp,show ε^4 * (x/ε)^2 = ε^2*x^2 by field_simp]

theorem ratio_bounds {x : ℝ} (e : ε ∈ Ioc (0:ℝ) 1) :
    ratio ε x ∈ Icc 1 (x^2) ∨ ratio ε x ∈ Icc (x^2) 1 := by
  have a : ε^2 ≤ 1 := by nlinarith [e.1,e.2]
  have d : 0 < 1+ε^2*x^2 := by positivity
  unfold ratio
  rcases le_total 1 (x^2) with h|h
  · left
    exact ⟨(le_div_iff₀ d).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h)]),
      (div_le_iff₀ d).mpr (by nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h h) (sq_nonneg ε)])⟩
  right
  exact ⟨(le_div_iff₀ d).mpr (by nlinarith [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sq_nonneg _) h).trans h) (sq_nonneg ε)]),
    (div_le_iff₀ d).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h)])⟩

theorem power_sq {x : ℝ} (p : 0 ≤ x) (γ : ℝ) : (x^2)^(γ/2) = x^γ := by
  rw [← Real.rpow_natCast_mul p]
  norm_num
  ring_nf

theorem frequency_bound {x : ℝ} (p : 0 < x) (e : ε ∈ Ioc (0:ℝ) 1) (γ : ℝ) :
    soft γ ε (x/ε) ≤ 1 + x^γ := by
  rw [at_distance γ e.1, ← power_sq p.le γ]
  have a := Real.rpow_nonneg (sq_nonneg x) (γ/2)
  have b := Real.rpow_nonneg (show (0:ℝ) ≤ 1 by norm_num) (γ/2)
  nth_rw 1 [← Real.one_rpow (γ/2)]
  rcases ratio_bounds (x := x) e with h|h <;> rcases le_total 0 (γ/2) with z|z
  · exact (Real.rpow_le_rpow (zero_le_one.trans h.1) h.2 z).trans (le_add_of_nonneg_left b)
  · exact (Real.rpow_le_rpow_of_nonpos one_pos h.1 z).trans (le_add_of_nonneg_right a)
  · exact (Real.rpow_le_rpow ((sq_nonneg _).trans h.1) h.2 z).trans (le_add_of_nonneg_right a)
  exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos p) h.1 z).trans (le_add_of_nonneg_left b)

theorem frequency_limit {x : ℝ} (p : 0 < x) (d : Sizes r) (γ : ℝ) :
    Tendsto (fun m => soft γ (r m) (x/r m)) atTop (𝓝 (x^γ)) := by
  have s : Tendsto (fun m => ratio (r m) x) atTop (𝓝 (x^2)) := by
    have t : ContinuousAt (fun y => ratio y x) 0 := by unfold ratio; fun_prop (disch := positivity)
    simpa [ratio,Function.comp_def] using t.tendsto.comp d.small
  simp_rw [fun m => at_distance γ (d.range m).1 x,← power_sq p.le γ]
  exact s.rpow_const (Or.inl (sq_pos_of_pos p).ne')

theorem homogeneous (γ : ℝ) (i j : Fin n) (x : Config n) :
    edgeAction γ φ i j x = ‖x i - x j‖^γ * edgeAction 0 φ i j x := by
  simp only [edgeAction,pairOp,contract,dot,diffusion,drift,Real.rpow_zero,
    one_mul, mul_one,mul_add,mul_assoc,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

end KacLandau.JointFisher.Recovery
end

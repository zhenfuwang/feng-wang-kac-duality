import KacLandau.JointFisherTensor

/-! # Smooth Markov approximants to each truncated collision rate -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open Finset
variable (γ : ℝ) (m k : ℕ)

private def sm (a b δ : ℝ) := (a+b-Real.sqrt ((a-b)^2 + δ*a*b))/2

private theorem sm_bound {a b δ : ℝ} (p : 0 < a) (q : 0 < b) (d : 0 < δ) (e : δ ≤ 1) :
    sm a b δ ∈ Icc 0 a := by
  let r := (a-b)^2 + δ*a*b
  have l : Real.sqrt r ≤ a+b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold r
    nlinarith [mul_le_mul_of_nonneg_right e (mul_pos p q).le]
  have h : b-a ≤ Real.sqrt r := by
    refine le_trans (le_abs_self (b-a)) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold r; nlinarith [mul_pos (mul_pos d p) q])
  change 0 ≤ (a+b-Real.sqrt r)/2 ∧ (a+b-Real.sqrt r)/2 ≤ a
  constructor <;> linarith

private theorem sm_zero (a b : ℝ) : sm a b 0 = min a b := by
  simp only [sm,zero_mul,add_zero,Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring

def smoothFreq (z : Velocity) :=
  sm ((m:ℝ)+1) ((‖z‖^2+radius k)^(γ/2)) (radius k)

theorem freq_smooth : ContDiff ℝ 1 (smoothFreq γ m k) := by
  have p := radius_pos k
  have b : ContDiff ℝ 1 (fun z : Velocity => (‖z‖^2+radius k)^(γ/2)) :=
    ((contDiff_id.norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun z => by positivity
  exact ((contDiff_const.add b).sub
    ((((contDiff_const.sub b).pow 2).add (contDiff_const.mul b)).sqrt
      (fun z => by positivity))).div_const _

theorem freq_bound (z : Velocity) : smoothFreq γ m k z ∈ Icc 0 (m+1:ℝ) := by
  have p := radius_pos k
  exact sm_bound (by positivity) (by positivity) p (by rw [radius,div_le_one (by positivity)]; simp)

theorem freq_tendsto {z : Velocity} (h : z ≠ 0) :
    Tendsto (fun k => smoothFreq γ m k z) atTop (𝓝 (freq γ m z)) := by
  have p := norm_pos_iff.mpr h
  have c : ContinuousAt (fun t => sm ((m:ℝ)+1) ((‖z‖^2+t)^(γ/2)) t) 0 := by
    have b : ContinuousAt (fun t : ℝ => (‖z‖^2+t)^(γ/2)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simp [p.ne']))
    unfold sm
    exact ((continuousAt_const.add b).sub (((continuousAt_const.sub b).pow 2).add
      ((continuousAt_id.mul continuousAt_const).mul b)).sqrt).div_const _
  have e : sm ((m:ℝ)+1) ((‖z‖^2+0)^(γ/2)) 0 = freq γ m z := by
    rw [add_zero,sm_zero,← Real.rpow_natCast_mul p.le]
    norm_num [freq,mul_div_cancel₀,mul_comm]
  rw [← e]
  exact c.tendsto.comp radius_lim

end JointFisher.Center

end KacLandau
end

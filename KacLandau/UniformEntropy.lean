import KacLandau.LogMoment
import KacLandau.UniformDual

/-! # Entropy per particle along varying times -/

noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace KacLandau

variable {γ M N : ℝ} {P : ∀ n, PDF (Config n)} {f : ℕ → PDF Velocity}
  (s : ∀ n, Slice γ M N (f n)) (e : ∀ n, NormalEnergy (f n))

include s e

theorem array_deviation :
    Tendsto (fun n => ((f n).tensor n).deviation n (f n).entropy) atTop (𝓝 0) := by
  have l := (tendsto_natCast_atTop_atTop.const_div_atTop (logBound M N)).sqrt
  rw [sqrt_zero] at l
  refine squeeze_zero' (.of_forall fun _ => PDF.deviation_nonneg _ _ _) ?_ l
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (s n).deviation (e n) n hn

theorem array_info (hc : ArrayContiguous (fun n => (P n).prob) (fun n => (f n).prob)) :
    Tendsto (fun n => ∫ x, infoTest n (f n).entropy (P n) ((f n).tensor n) x ∂(P n).prob)
      atTop (𝓝 0) := by
  apply hc (fun n => infoTest n (f n).entropy (P n) ((f n).tensor n))
  have d := (array_deviation s e).add (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
  rw [add_zero] at d
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg (infoTest _ _ _ _).nonneg) ?_ d
  filter_upwards [eventually_gt_atTop 0] with n hn
  have i := (e n).log_int (s n).one (s n).cap
  simpa only [PDF.prob_tensor] using (P n).info_test_le ((f n).tensor n)
    (PDF.tensor_log_int i n) (show (0:ℝ) < n by positivity) (f n).entropy

/-- The information per particle itself converges in mean absolute deviation. -/
theorem array_information (hc : ArrayContiguous (fun n => (P n).prob) (fun n => (f n).prob))
    (p : ∀ n, NormalSystem (P n)) (b : ∀ n, ∀ᵐ x, P n x ≤ M^n) :
    Tendsto (fun n => (P n).deviation n (f n).entropy) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => .of_forall fun _ =>
    hy.trans_le (PDF.deviation_nonneg _ _ _),fun ε he => ?_⟩
  let a := ε / 4
  have ha : 0 < a := div_pos he (by norm_num)
  let Z := max 1 (∫ x, exp (-(a * kinetic x)))
  have hz : 1 ≤ Z := le_max_left _ _
  let K := 1 + √(logBound M N) + log M + log Z
  have r := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have l := (((((array_info s e hc).const_mul K).add_const (a*3)).add r).add
    (array_deviation s e)).add r
  rw [mul_zero,zero_add,add_zero,add_zero,add_zero] at l
  have small : a*3 < ε := by unfold a; linarith
  filter_upwards [l.eventually (gt_mem_nhds small),eventually_gt_atTop 0] with n hn np
  have t := PDF.tensor_exp (gaussian_int a ha) (le_max_right (1:ℝ) _) n
  have nn (x : Config n) : 0 ≤ a * energy x := mul_nonneg ha.le (energy_nn x)
  have hm := (s n).one
  have y := ((p n).energy_int.const_mul a)
  have hp := (P n).log_int (one_le_pow₀ hm) (b n) nn y t.1
  have hq := PDF.tensor_log_int ((e n).log_int hm (s n).cap) n
  have h := PDF.compare_deviation hp hq n np hm hz (b n) (f n).entropy y nn t.1 t.2
  have z : (∫ x, a * energy x ∂(P n).prob) / n ≤ a*3 := by
    rw [integral_const_mul,(p n).energy_eq,div_le_iff₀ (by positivity),mul_assoc]
  have k : 1 + |(f n).entropy| + log M + log Z ≤ K :=
    add_le_add (add_le_add (add_le_add le_rfl ((s n).entropy_bound (e n))) le_rfl) le_rfl
  exact h.trans_lt ((add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right k (integral_nonneg (infoTest _ _ _ _).nonneg)) z)
      le_rfl) le_rfl) le_rfl).trans_lt hn)

theorem array_entropy (hc : ArrayContiguous (fun n => (P n).prob) (fun n => (f n).prob))
    (p : ∀ n, NormalSystem (P n)) (b : ∀ n, ∀ᵐ x, P n x ≤ M^n) :
    Tendsto (fun n => (P n).entropy / n - (f n).entropy) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (array_information s e hc p b)
  have y := PDF.tensor_exp (gaussian_int 1 one_pos) (le_max_right (1:ℝ) _) n
  exact PDF.entropy_le_dev ((P n).log_int (one_le_pow₀ (s n).one) (b n)
    energy_nn (p n).energy_int (by simpa [energy] using y.1)) _ _

end KacLandau
end

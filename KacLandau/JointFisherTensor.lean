import KacLandau.JointFisherArray
import KacLandau.JointFisherProduct

/-! # Additivity for independent tensor data with weak derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace InitialScore
open MaxwellMolecules JointFisher
variable {γ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}
    (h : InitialScore γ R p)

include h
theorem tensor_score (n) :
    WeakScore (R.tensor n) ((h.stack_mem n).toLp _) := by
  intro v
  rw [inner_identity,Field.average]
  have r : (∫ x, ∑ i, (h.stack_mem n).toLp _ x i * coord i (v.val x) ∂(R.tensor n).prob) =
      ∫ x, ∑ i : Index n, p (x i.1) i.2 * coord i (v.val x) ∂(R.tensor n).prob := by
    apply integral_congr_ae
    filter_upwards [(h.stack_mem n).coeFn_toLp] with x b
    rw [b]
    rfl
  rw [r,PDF.prob_tensor]
  have d (i : Index n) : ContDiff ℝ 1 (coord i ∘ v.val) := (coord i).contDiff.comp v.smooth
  have k (i : Index n) : HasCompactSupport (coord i ∘ v.val) := v.support.comp_left (map_zero _)
  have a (i) := h.joint_partial i (d i) (k i)
  simp_rw [div_sum]
  erw [integral_finsetSum _ (fun i _ => (a i).2.1),
    integral_finsetSum _ (fun i _ => (a i).1),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(a i).2.2,neg_neg]

theorem tensor_jointFisher (n) :
    (R.tensor n).jointFisher = ENNReal.ofReal (n * ∫ v, vecSq (p v) ∂R.prob) := by
  rw [(h.tensor_score n).eq_integral,← h.stack_average n]
  congr 1
  apply integral_congr_ae
  filter_upwards [(h.stack_mem n).coeFn_toLp] with x b
  rw [b]

theorem tensor_jointFisher_le (n) :
    (R.tensor n).jointFisher ≤ ENNReal.ofReal (n * information γ R p) := by
  rw [h.tensor_jointFisher]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold information infoDensity
  rw [← PDF.expect]
  exact integral_mono h.score_sq_int h.finite fun v => le_mul_of_one_le_left
    (vecSq_nn (p v)) (br_ge ((theta_nn γ).trans (theta_fisher γ)) v)

end InitialScore

end KacLandau
end

import KacLandau.JointFisherCenterProjection
import KacLandau.JointFisherScoreMean

/-! # Tensor data and propagation of the collective score for every interaction power -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


open JointFisher JointFisher.Center
open scoped RealInnerProductSpace
variable {γ δ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}

theorem InitialScore.tensor_shiftFisher (h : InitialScore δ R p) (u : Velocity) (n : ℕ) :
    (R.tensor n).shiftFisher u = ENNReal.ofReal
      (n * ∫ v, dot (p v) u.ofLp ^ 2 ∂R.prob) := by
  obtain ⟨i,q,z⟩ := h.directional u
  rw [projection_formula u (h.tensor_score n),← InitialScore.sum_sq i q z n,← R.prob_tensor]
  congr 1
  apply integral_congr_ae
  filter_upwards [(h.stack_mem n).coeFn_toLp] with x a
  rw [a,PiLp.inner_apply,Fintype.sum_prod_type]
  simp [InitialScore.stack,dot,shift,mul_comm]

/-- L² control in each joint translation direction, for every exponent
and every time including the terminal time. The score is tested against
arbitrary compact C¹ functions of all particle variables. -/
theorem IntegratedWeak.common_score
    (a : IntegratedWeak (landauMaster γ n) T (R.tensor n) F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (h : InitialScore δ R p)
    (ht : t ∈ Icc 0 T) (u : Velocity) :
    ∃ w : ScalarScore (F t), IsScore (F t) u w ∧
      (∫ x, (w x)^2 ∂(F t).prob) ≤ n * ∫ v, dot (p v) u.ofLp ^ 2 ∂R.prob := by
  have b := a.shiftFisher_le_initial u lo hi ht
  rw [h.tensor_shiftFisher] at b
  obtain ⟨w,d,_⟩ := Center.score (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)
  refine ⟨w,d,?_⟩
  rw [d.eq_integral,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))] at b
  exact b

/-- The complete 3N-dimensional estimate for Maxwell molecules, without
smoothness or strict positivity at time zero. -/
theorem IntegratedWeak.tensor_jointScore
    (a : IntegratedWeak (landauMaster 0 n) T (R.tensor n) F)
    (h : InitialScore δ R p) (ht : t ∈ Icc 0 T) :
    ∃ w : Scores (F t), WeakScore (F t) w ∧
      (∫ x, ‖w x‖^2 ∂(F t).prob) ≤ n * ∫ v, vecSq (p v) ∂R.prob := by
  have b := a.jointFisher_le_initial ht
  rw [h.tensor_jointFisher] at b
  obtain ⟨w,d⟩ := finite_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)
  refine ⟨w,d,?_⟩
  rw [d.eq_integral,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => vecSq_nn _)))] at b
  exact b

end KacLandau
end

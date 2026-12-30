import KacLandau.JointFisherPropagation

/-! # Full Cartesian score vector of an independent sample -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace InitialScore
open MaxwellMolecules JointFisher
variable {γ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}
    (h : InitialScore γ R p)

def stack (p : Velocity → KacLandau.Vec) (x : Config n) : JointFisher.Vec n :=
  WithLp.toLp 2 (fun i : Index n => p (x i.1) i.2)

theorem stack_sq (x : Config n) : ‖stack p x‖^2 = ∑ i, vecSq (p (x i)) := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
  simp [stack,vecSq,sq]

include h

theorem score_sq_int : Integrable (fun v => vecSq (p v)) R.prob := by
  have m : Measurable (fun v => vecSq (p v)) :=
    Finset.measurable_sum _ (fun i _ => (h.meas i).pow_const 2)
  refine h.finite.mono_nonneg m.aestronglyMeasurable (ae_of_all _ fun _ => vecSq_nn _)
    (ae_of_all _ fun v => ?_)
  exact le_mul_of_one_le_left (vecSq_nn (p v))
    (br_ge ((theta_nn γ).trans (theta_fisher γ)) v)

theorem stack_mem (n) : MemLp (stack (n := n) p) 2 (R.tensor n).prob := by
  have m : Measurable (stack (n := n) p) :=
    (WithLp.measurable_toLp 2 (Index n → ℝ)).comp (Measurable.of_eval fun i : Index n =>
      (h.meas i.2).comp (measurable_pi_apply i.1))
  rw [memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable,PDF.prob_tensor]
  simp_rw [stack_sq]
  exact integrable_finsetSum _ fun i _ =>
    (mp_eval R.prob i).integrable_comp_of_integrable h.score_sq_int

theorem stack_average (n) :
    (∫ x, ‖stack p x‖^2 ∂(R.tensor n).prob) = n * ∫ v, vecSq (p v) ∂R.prob := by
  simp only [PDF.prob_tensor,stack_sq]
  have j (i : Fin n) (_ : i ∈ Finset.univ) :=
    (mp_eval R.prob i).integrable_comp_of_integrable h.score_sq_int
  erw [integral_finsetSum _ j]
  have e (i : Fin n) : (∫ x : Config n, vecSq (p (x i)) ∂law n R.prob) =
      ∫ v, vecSq (p v) ∂R.prob := mp_int (mp_eval R.prob i) h.score_sq_int
  simpa using (Finset.sum_congr rfl (s₂ := Finset.univ) (fun i _ => e i))

end InitialScore

end KacLandau
end

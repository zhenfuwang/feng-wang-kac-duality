import KacLandau.JointRecoveryScores

/-! # Strong convergence of the square-root weighted weak scores -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open MaxwellMolecules
open scoped RealInnerProductSpace
variable {R Q : PDF (Config n)} {w : Scores R}


theorem three_terms (a b u v : JointFisher.Vec n) :
    ‖a-b‖^2 ≤ 3 * (‖a+u‖^2 + ‖u-v‖^2 + ‖b+v‖^2) := by
  have e : a-b = (a+u)-(u-v)-(b+v) := by abel
  have l : ‖a-b‖ ≤ ‖a+u‖ + ‖u-v‖ + ‖b+v‖ := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) l 2).trans ?_
  nlinarith [sq_nonneg (‖a+u‖-‖u-v‖),sq_nonneg (‖a+u‖-‖b+v‖),sq_nonneg (‖u-v‖-‖b+v‖)]

theorem compare_score (z : Scores Q) (w : Scores R) (v : Field n) :
    (∫ x, ‖weighted Q z x - weighted R w x‖^2) ≤ 3 *
      (‖z + v.image Q‖^2 +
        (∫ x, ‖weighted Q (flatten ∘ v.val) x - weighted R (flatten ∘ v.val) x‖^2) +
        ‖w + v.image R‖^2) := by
  have a := (score_mem z).add (field_mem Q v)
  have b := (field_mem Q v).sub (field_mem R v)
  have c := (score_mem w).add (field_mem R v)
  have i := (memLp_two_iff_integrable_sq_norm a.1).mp a
  have j := (memLp_two_iff_integrable_sq_norm b.1).mp b
  have k := (memLp_two_iff_integrable_sq_norm c.1).mp c
  rw [← weighted_gap,← weighted_gap]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((i.add j).add k).const_mul 3) (ae_of_all _ fun x => three_terms _ _ _ _)).trans_eq ?_
  rw [integral_const_mul,integral_add' (i.add j) k,integral_add' i j]
  rfl

theorem strong_score (h : WeakScore R w)
    {z : ∀ m, Scores (approxLaw R m)} (j : ∀ m, WeakScore (approxLaw R m) (z m)) :
    Tendsto (fun m => ∫ x, ‖weighted (approxLaw R m) (z m) x - weighted R w x‖^2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨v,b⟩ := dense (-w) (Real.sqrt_pos.mpr (show 0 < ε/8 by positivity))
  rw [neg_sub_left,norm_neg,add_comm] at b
  have c := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [Real.sq_sqrt (by positivity)] at c
  have d := (((gap_limit h j v).add (field_limit R v)).add_const (‖w+v.image R‖^2)).const_mul 3
  filter_upwards [d.eventually (gt_mem_nhds (show 3 * (‖w+v.image R‖^2 + 0 +
    ‖w+v.image R‖^2) < ε from by linarith))] with m b
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (compare_score (z m) w v).trans_lt b

end KacLandau.JointFisher.Recovery
end

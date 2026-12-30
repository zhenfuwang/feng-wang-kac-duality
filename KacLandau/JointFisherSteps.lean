import KacLandau.JointFisherRates

/-! # Smoothing a single collision step at fixed mesh -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open Finset
variable (γ : ℝ) (m k : ℕ)

def smoothWeight (l : Label n) (x : Config n) := reserve n *
  (radius m * smoothFreq γ m k (x l.1 - x l.2.1))

theorem weight_bound (l : Label n) (x : Config n) :
    smoothWeight γ m k l x ∈ Icc 0 (reserve n) := by
  have b := freq_bound γ m k (x l.1 - x l.2.1)
  refine ⟨mul_nonneg (reserve_pos _).le (mul_nonneg (radius_pos _).le b.1),
    mul_le_of_le_one_right (reserve_pos _).le ?_⟩
  refine (mul_le_mul_of_nonneg_left b.2 (radius_pos m).le).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

def smoothEdge (l : Label n) : Jump (Config n) where
  go := hit l (radius m)
  back := hit l (-radius m)
  mp := collide_mp _ _ _ _ _
  invmp := collide_mp _ _ _ _ _
  left := collide_inv _ _ _ _ _
  right := (edge γ m l).right
  rate := smoothWeight γ m k l
  meas := measurable_const.mul (measurable_const.mul ((freq_smooth γ m k).continuous.measurable.comp
    ((measurable_pi_apply l.1).sub (measurable_pi_apply l.2.1))))
  bound x := ⟨(weight_bound _ _ _ _ _).1, (weight_bound _ _ _ _ _).2.trans (reserve_one _)⟩
  same x := by simp only [hit,smoothWeight,smoothFreq,relative,norm_turn]

def smoothBatch (n : ℕ) : Mix (Label n) (Config n) where
  edges := smoothEdge γ m k
  bound x := by
    have a := sum_le_card_nsmul univ (fun i : Label n => smoothWeight γ m k i x) (reserve n)
      (fun i _ => (weight_bound _ _ _ _ _).2)
    rw [card_univ,nsmul_eq_mul,reserve,← mul_div_assoc,mul_one] at a
    refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc,div_le_one (by positivity)]
    linarith

theorem batch_tendsto (f : Config n → ℝ) (x : Config n) :
    Tendsto (fun k => (smoothBatch γ m k n).apply f x) atTop (𝓝 ((batch γ m n).apply f x)) := by
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun l _ => ?_)
  by_cases e : x l.1 - x l.2.1 = 0
  · simp only [smoothBatch,batch,edge,smoothEdge,Jump.delta,hit,collide,e,push,
      turn_origin,sub_self,smul_zero,map_zero,add_zero,← two_mul,mul_zero]
    exact tendsto_const_nhds
  exact ((tendsto_const_nhds.mul ((freq_tendsto γ m e).const_mul _))).mul_const _

end JointFisher.Center

end KacLandau
end

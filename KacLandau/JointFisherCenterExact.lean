import KacLandau.JointFisherCenterScore

/-! # Exact common-direction Fisher information and weak derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open scoped RealInnerProductSpace
variable {u : Velocity}

theorem dense (w : ScalarScore P) (u : Velocity) {ε : ℝ} (p : 0 < ε) :
    ∃ v : Probe u n, ‖w - v.image P‖ ≤ ε := by
  obtain ⟨g,k,d,b⟩ := (Lp.memLp w).exist_eLpNorm_sub_le (by norm_num) (by norm_num) p
  let v : Probe u n := ⟨g,dir (shift n u) g,d.of_le (by norm_cast),k,fun _ => rfl⟩
  refine ⟨v,?_⟩
  rw [Lp.norm_def]
  apply le_trans _ (ENNReal.toReal_ofReal p.le).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) b
  filter_upwards [Lp.coeFn_sub w (v.image P),v.image_ae P] with x a r
  rw [a,Pi.sub_apply,Pi.sub_apply,r]

namespace IsScore
variable {w : ScalarScore P} (h : IsScore P u w)
include h

theorem gap (v : Probe u n) :
    (∫ x, payoff v.test v.slope x ∂P.prob) = ‖w‖^2 - ‖w + v.image P‖^2 := by
  rw [v.objective,norm_add_sq_real,h v]
  ring

theorem eq : P.shiftFisher u = ENNReal.ofReal (‖w‖^2) := by
  have a : P.shiftFisher u ≤ ENNReal.ofReal (‖w‖^2) := by
    refine iSup_le (fun v : Probe u n => ENNReal.ofReal_le_ofReal ?_)
    rw [h.gap]
    exact sub_le_self _ (sq_nonneg _)
  have b := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a
  refine le_antisymm a ((ENNReal.ofReal_le_iff_le_toReal b).mpr ?_)
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨v,j⟩ := dense (-w) u (Real.sqrt_pos.mpr p)
  rw [neg_sub_left,norm_neg,add_comm] at j
  have z := pow_le_pow_left₀ (norm_nonneg _) j 2
  rw [Real.sq_sqrt p.le] at z
  have k := v.ok.le b
  rw [h.gap v] at k
  linarith

theorem eq_integral : P.shiftFisher u = ENNReal.ofReal (∫ x, (w x)^2 ∂P.prob) := by
  rw [h.eq,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem distribution {f : Config n → ℝ} (d : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ x, dir (shift n u) f x ∂P.prob) = -∫ x, w x * f x ∂P.prob := by
  let v : Probe u n := ⟨f,dir (shift n u) f,d,k,fun _ => rfl⟩
  have e := h v
  rw [L2.inner_def] at e
  have r : (∫ x, w x * f x ∂P.prob) = -v.average P := by
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [v.image_ae P] with x a
    rw [a]
    simp [v,mul_comm]
  rw [r,neg_neg]
  rfl

end IsScore
end JointFisher.Center

end KacLandau
end

import KacLandau.CompactTest
import KacLandau.Approx
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth nonnegative approximations with a common cap

First approximate in L¹ by a smooth compactly supported function.
A smooth scalar truncation preserves the support, clips negative values,
and imposes a cap independent of the accuracy of the approximation.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix

def truncateValue (M τ x : ℝ) :=
  x * smoothTransition (x / τ) * smoothTransition (2 * M + 1 - x)

variable {M τ x y : ℝ}

theorem truncate_bounds (m : 0 ≤ M) (p : 0 < τ) (x : ℝ) :
    truncateValue M τ x ∈ Icc 0 (2 * M + 1) ∧ truncateValue M τ x ≤ max x 0 := by
  unfold truncateValue
  rcases le_total x 0 with a|a
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg a p.le)]
    simp [show 0 ≤ 2 * M + 1 by positivity]
  have l := mul_nonneg a (smoothTransition.nonneg (x/τ))
  have q := mul_nonneg l (smoothTransition.nonneg (2*M+1-x))
  have r := (mul_le_of_le_one_right l (smoothTransition.le_one (2*M+1-x))).trans
    (mul_le_of_le_one_right a (smoothTransition.le_one _))
  refine ⟨⟨q,?_⟩,r.trans (le_max_left _ _)⟩
  rcases le_total x (2*M+1) with e|e
  · exact r.trans e
  rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr e),mul_zero]
  positivity

theorem truncate_error (p : 0 < τ) (h : y ∈ Icc 0 M) (x : ℝ) :
    |y - truncateValue M τ x| ≤ |y - x| + min y τ := by
  obtain ⟨⟨l,_⟩,u⟩ := truncate_bounds (h.1.trans h.2) p x
  have b := le_min h.1 p.le
  have c := (le_abs_self (y-x))
  have d := neg_le_abs (y-x)
  rw [abs_le]
  constructor
  · rcases le_total x 0 with r|r
    · rw [max_eq_right r] at u
      linarith [abs_nonneg (y-x),h.1]
    rw [max_eq_left r] at u
    linarith
  rcases le_total (2*M) x with a|a
  · linarith [h.2]
  rcases le_total τ x with r|r
  · rw [truncateValue,smoothTransition.one_of_one_le ((one_le_div p).mpr r),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*M+1-x),mul_one,mul_one]
    exact c.trans (le_add_of_nonneg_right b)
  rcases le_total y τ with e|e
  · rw [min_eq_left e]; linarith [abs_nonneg (y-x)]
  rw [min_eq_right e]
  linarith

variable (P : PDF Velocity)

theorem floor_small :
    Tendsto (fun k => ∫ v, min (P v) (shrink k)) atTop (𝓝 0) := by
  rw [← integral_zero Velocity ℝ]
  refine tendsto_integral_of_dominated_convergence P.val
    (fun k => (P.meas.min measurable_const).aestronglyMeasurable)
    P.int (fun k => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · rw [Real.norm_of_nonneg (le_min (P.nonneg v) (shrink_pos k).le)]
    exact min_le_left _ _
  simpa only [min_eq_right (P.nonneg v)] using
    (tendsto_const_nhds (x := P v)).min shrink_lim

theorem smooth_core (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) {ε : ℝ} (p : 0 < ε) :
    ∃ g : Velocity → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      (∀ x, g x ∈ Icc 0 (2*M+1)) ∧ lOne (P.val - g) ≤ ε := by
  obtain ⟨f,k,d,a⟩ := lOne_approx P.int (half_pos p)
  obtain ⟨j,r⟩ := ((floor_small P).eventually (gt_mem_nhds (half_pos p))).exists
  let g := fun x => truncateValue M (shrink j) (f x)
  have l : HasCompactSupport g := k.mul_right.mul_right
  have s : ContDiff ℝ ∞ g := by
    unfold g truncateValue
    fun_prop
  have i : Integrable f := d.continuous.integrable_of_hasCompactSupport k
  have h : Integrable (fun v => min (P v) (shrink j)) :=
    P.int.mono' (P.meas.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (le_min (P.nonneg v) (shrink_pos j).le)]
        exact min_le_left _ _)
  refine ⟨g,l,s,fun x => (truncate_bounds m (shrink_pos j) (f x)).1,?_⟩
  unfold lOne at a ⊢
  refine (integral_mono_ae (P.int.sub (s.continuous.integrable_of_hasCompactSupport l)).abs
    ((P.int.sub i).abs.add h) (b.mono fun v hv =>
      truncate_error (shrink_pos j) ⟨P.nonneg v,hv⟩ (f v))).trans ?_
  rw [integral_add' (P.int.sub i).abs h]
  exact (add_le_add a r.le).trans_eq (add_halves ε)

end KacLandau.Appendix
end

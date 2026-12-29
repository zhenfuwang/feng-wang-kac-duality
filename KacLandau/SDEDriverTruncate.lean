import KacLandau.SDEMartingale

/-!
# Quadratic truncation for a drift with only a first moment

A bounded test minus an absolutely continuous drift can be square integrable
even when the drift density itself has no second moment. We use tangent
lines to the square function, with slopes restricted to a bounded interval.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace KacLandau.SDE.Driver

def clip (R a : ℝ) := max (-R) (min R a)
def quad (R a : ℝ) := 2 * clip R a * a - clip R a ^ 2

variable {a b R : ℝ}

theorem clip_le (h : 0 ≤ R) (a : ℝ) : |clip R a| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq (h : |a| ≤ R) : clip R a = a := by
  rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_abs (h : 0 ≤ R) (a : ℝ) : |clip R a| ≤ |a| := by
  rcases le_total |a| R with k|k
  · rw [clip_eq k]
  · exact (clip_le h a).trans k

theorem clip_diff (R a b : ℝ) : |clip R b - clip R a| ≤ |b-a| := by
  have f : LipschitzWith 1 (clip R) :=
    by convert ((LipschitzWith.const (-R)).max ((LipschitzWith.const R).min (LipschitzWith.id (α := ℝ)))) using 1 <;> first | rfl | simp
  simpa [Real.dist_eq] using f.dist_le_mul b a

theorem quad_max {y : ℝ} (hy : |y| ≤ R) (a : ℝ) :
    2*y*a-y^2 ≤ quad R a := by
  obtain ⟨p,q⟩ := abs_le.mp hy
  unfold quad clip
  rcases le_total R a with l|l
  · rw [min_eq_left l,max_eq_right (p.trans q)]
    nlinarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr l),sq_nonneg (R-y)]
  rw [min_eq_right l]
  rcases le_total a (-R) with k|k
  · rw [max_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr k),sq_nonneg (R+y)]
  rw [max_eq_right k]
  nlinarith [sq_nonneg (a-y)]

theorem quad_nonneg (h : 0 ≤ R) (a : ℝ) : 0 ≤ quad R a := by
  simpa using quad_max (y := 0) (by simpa using h) a

theorem quad_sq (R a : ℝ) : quad R a ≤ a^2 := by
  unfold quad
  nlinarith [sq_nonneg (a - clip R a)]

theorem quad_le (h : 0 ≤ R) (a : ℝ) : quad R a ≤ 2*R*|a| := by
  refine (sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  exact clip_le h a

theorem quad_diff (h : 0 ≤ R) (a b : ℝ) :
    |quad R b - quad R a - 2 * clip R a * (b-a)| ≤
       2 * |clip R b - clip R a| * |b-a| := by
  have lo := quad_max (clip_le h a) b
  have hi := quad_max (clip_le h b) a
  rw [abs_of_nonneg (by unfold quad at *; linarith :
    0 ≤ quad R b - quad R a - 2 * clip R a * (b-a))]
  refine le_trans (b := 2 * (clip R b - clip R a) * (b-a)) ?_ ?_
  · unfold quad at *
    linarith
  · simpa [abs_mul] using le_abs_self (2 * (clip R b - clip R a) * (b-a))

end KacLandau.SDE.Driver
end

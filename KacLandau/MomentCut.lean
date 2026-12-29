import KacLandau.RadialPower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Truncating the derivative of a high moment

The derivative is bounded, so the moment has at most energy growth.
The gap inequality below is needed when one velocity is much larger
than the other in a hard-potential collision.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

theorem deriv_compare {u v u' v' : ℝ → ℝ} {x y : ℝ} (xy : x ≤ y)
    (a : ∀ s ∈ Icc x y, HasDerivAt u (u' s) s)
    (b : ∀ s ∈ Icc x y, HasDerivAt v (v' s) s)
    (e : ∀ s ∈ Icc x y, u' s ≤ v' s) (h : u x ≤ v x) : u y ≤ v y := by
  have d (s) (hs : s ∈ Icc x y) := (b s hs).sub (a s hs)
  have m : MonotoneOn (v-u) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt (fun s hs => (d s hs).continuousAt))
      (f' := v'-u') (fun s hs => (d s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr (e s (interior_subset hs)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h).trans (m (left_mem_Icc.mpr xy)
    (right_mem_Icc.mpr xy) xy))

theorem pow_gap {q X Y : ℝ} (a : 1 ≤ q) (y : 0 < Y) (b : Y ≤ X) :
    q * Y ^ (q-1) * (X-Y) ≤ X ^ q - Y ^ q := by
  have d (s : ℝ) (hs : s ∈ Icc Y X) : HasDerivAt (fun t => t ^ q)
      (q * s ^ (q-1)) s := by
    simpa only [one_mul] using (hasDerivAt_id' s).rpow_const (p := q)
      (Or.inl (y.trans_le hs.1).ne')
  refine (convex_Icc Y X).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => t ^ q) (continuousOn_of_forall_continuousAt
      fun s hs => (d s hs).continuousAt)
    (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    ?_ Y (left_mem_Icc.mpr b) X (right_mem_Icc.mpr b) b
  intro s hs
  rw [(d _ (interior_subset hs)).deriv]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow y.le (interior_subset hs).1 (by linarith)) (by linarith)

structure MomentCut where
  q : ℝ
  d : ℝ
  lo : 2 ≤ q
  hi : q ≤ 4
  pos : 0 < d

namespace MomentCut

variable (c : MomentCut) {x y : ℝ}

def base (x : ℝ) := x / (1 + c.d * x)

def slope (x : ℝ) := c.base x ^ c.q

def bend (x : ℝ) := c.q * c.slope x / (x * (1 + c.d * x))

def value (x : ℝ) := c.slope 1 + ∫ s in (1:ℝ)..x, c.slope s

theorem q_pos : 0 < c.q := by linarith [c.lo]

theorem denom (p : 0 < x) : 0 < 1 + c.d * x := by have := c.pos; positivity

theorem base_pos (p : 0 < x) : 0 < c.base x := div_pos p (c.denom p)

theorem base_le (p : 0 < x) : c.base x ≤ x :=
  div_le_self p.le (le_add_of_nonneg_right (mul_nonneg c.pos.le p.le))

theorem base_cap (p : 0 < x) : c.base x ≤ c.d⁻¹ := by
  rw [base,← one_div,div_le_div_iff₀ (c.denom p) c.pos]
  linarith

theorem slope_pos (p : 0 < x) : 0 < c.slope x := Real.rpow_pos_of_pos (c.base_pos p) _

theorem slope_le (p : 0 < x) : c.slope x ≤ x ^ c.q :=
  Real.rpow_le_rpow (c.base_pos p).le (c.base_le p) c.q_pos.le

theorem slope_cap (p : 0 < x) : c.slope x ≤ (c.d⁻¹) ^ c.q :=
  Real.rpow_le_rpow (c.base_pos p).le (c.base_cap p) c.q_pos.le

theorem bend_pos (p : 0 < x) : 0 < c.bend x :=
  div_pos (mul_pos c.q_pos (c.slope_pos p)) (mul_pos p (c.denom p))

theorem bend_le (p : 0 < x) : x * c.bend x ≤ 4 * c.slope x := by
  rw [bend,← mul_div_assoc,div_le_iff₀ (mul_pos p (c.denom p))]
  calc
    _ ≤ x * (4 * c.slope x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c.hi (c.slope_pos p).le) p.le
    _ ≤ 4 * c.slope x * (x * (1 + c.d * x)) := by
      rw [mul_comm x (4 * _)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right p.le
        (le_add_of_nonneg_right (mul_nonneg c.pos.le p.le)))
        (mul_nonneg (by norm_num) (c.slope_pos p).le)

theorem base_deriv (p : 0 < x) : HasDerivAt c.base (1 / (1+c.d*x)^2) x := by
  refine ((hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).const_mul c.d).const_add 1)
    (c.denom p).ne').congr_deriv ?_
  ring

theorem slope_deriv (p : 0 < x) : HasDerivAt c.slope (c.bend x) x := by
  refine ((c.base_deriv p).rpow_const (p := c.q) (Or.inl (c.base_pos p).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (c.base_pos p).ne',bend,slope,base]
  have := c.denom p
  field_simp

theorem value_deriv (p : 0 < x) : HasDerivAt c.value (c.slope x) x := by
  have i : ContinuousOn c.slope (uIcc 1 x) := by
    intro s hs
    exact (c.slope_deriv ((lt_min one_pos p).trans_le hs.1)).continuousAt.continuousWithinAt
  have m : Measurable c.slope := by unfold slope base; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right i.intervalIntegrable
    m.stronglyMeasurable.stronglyMeasurableAtFilter (c.slope_deriv p).continuousAt).const_add _

theorem slope_mono (p : 0 < y) (e : y ≤ x) : c.slope y ≤ c.slope x := by
  apply Real.rpow_le_rpow (c.base_pos p).le _ c.q_pos.le
  rw [base,base,div_le_div_iff₀ (c.denom p) (c.denom (p.trans_le e))]
  linarith

@[simp] theorem value_one : c.value 1 = c.slope 1 := by simp [value]

theorem value_bounds (e : 1 ≤ x) : c.value x ≤ x * c.slope x ∧ x * c.slope x ≤ 5 * c.value x := by
  have p (s) (hs : s ∈ Icc 1 x) : 0 < s := zero_lt_one.trans_le hs.1
  have a (s) (hs : s ∈ Icc 1 x) := (hasDerivAt_id' s).fun_mul (c.slope_deriv (p s hs))
  have b (s) (hs : s ∈ Icc 1 x) := c.value_deriv (p s hs)
  constructor
  · refine deriv_compare e b a ?_ (by simp)
    intro s hs
    have := mul_nonneg (p s hs).le (c.bend_pos (p s hs)).le
    linarith
  · refine deriv_compare e a (fun s hs => (b s hs).const_mul 5) ?_ ?_
    · intro s hs
      linarith [c.bend_le (p s hs)]
    simp only [one_mul,c.value_one]
    linarith [c.slope_pos one_pos]

theorem value_pos (e : 1 ≤ x) : 0 < c.value x := by
  have p := zero_lt_one.trans_le e
  linarith [(c.value_bounds e).2,mul_pos p (c.slope_pos p)]

theorem gap (p : 0 < y) (e : y ≤ x) :
    c.bend y * y * (x-y) / x ≤ c.slope x - c.slope y := by
  have u := p.trans_le e
  have a := c.denom p
  have b := c.denom u
  have m : c.base y ≤ c.base x := by
    rw [base,base,div_le_div_iff₀ a b]
    linarith
  refine le_trans ?_ (pow_gap (by linarith [c.lo] : 1 ≤ c.q) (c.base_pos p) m)
  have eq : c.q * c.base y ^ (c.q-1) * (c.base x - c.base y) =
      c.bend y * (x-y) * ((1+c.d*y)/(1+c.d*x)) := by
    have j : c.base x - c.base y = (x-y) / ((1+c.d*x)*(1+c.d*y)) := by
      rw [base,base,div_sub_div _ _ b.ne' a.ne']
      ring
    rw [Real.rpow_sub_one (c.base_pos p).ne',j,bend,slope]
    generalize c.base y ^ c.q = z
    rw [base]
    field_simp
  rw [eq,show c.bend y*y*(x-y)/x = c.bend y * (x-y) * (y/x) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (c.bend_pos p).le (sub_nonneg.mpr e))
  rw [div_le_div_iff₀ u b]
  linarith

end MomentCut
end KacLandau
end

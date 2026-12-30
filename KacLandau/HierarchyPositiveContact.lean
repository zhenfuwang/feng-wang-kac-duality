import KacLandau.HierarchyPositiveBounds

/-! # Excluding a positive interior maximum by the parabolic equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Expansion
variable {γ M t b s r C L κ B : ℝ} {f : Curve} {a : ScalarField} {z x : Velocity}

def weight (C L s t : ℝ) := C * Real.exp (-L*(t-s))
def radiusSq (r b s t : ℝ) := r + b*(t-s)
def subsolution (C L s r b : ℝ) (z : Velocity) (t : ℝ) (x : Velocity) :=
  weight C L s t * cap (radiusSq r b s t) z x ^ 2

theorem time (C L s r b : ℝ) (z : Velocity) (t : ℝ) (x : Velocity) :
    HasDerivAt (fun u => subsolution C L s r b z u x)
      (weight C L s t * (2*b*cap (radiusSq r b s t) z x - L*cap (radiusSq r b s t) z x ^ 2)) t := by
  have j := (hasDerivAt_id' t).sub_const s
  convert (((j.const_mul (-L)).exp.const_mul C).mul
    ((((j.const_mul b).const_add r).sub_const (kinetic (x-z))).pow 2)) using 1
  all_goals first | rfl | (dsimp [cap,weight,radiusSq]; ring)

theorem no_contact (h : SmoothSolution γ M f a) (reg : Regular f a) (tp : 0 < t) (st : s < t)
    (cp : 0 < C) (bp : 0 ≤ b) (b0 : 0 ≤ B)
    (k : ∀ v : Velocity, κ * kinetic v ≤ form (aBar γ (f t).val x) v.ofLp v.ofLp)
    (u : (∑ i, aBar γ (f t).val x i i) ≤ 3*B) (w : cBar γ (f t).val x ≤ B)
    (sl : ∀ q d : ℝ, r ≤ q+d → 2*b*q - L*q^2 + B*q^2 < 8*κ*d - 4*q*(3*B))
    (q : 0 < cap (radiusSq r b s t) z x)
    (e : 0 < subsolution C L s r b z t x - f t x)
    (m : ∀ᶠ y in 𝓝 x, subsolution C L s r b z t y - f t y ≤
      subsolution C L s r b z t x - f t x)
    (l : ∀ᶠ u in 𝓝[<] t, subsolution C L s r b z u x - f u x ≤
      subsolution C L s r b z t x - f t x) : False := by
  let c := weight C L s t
  let Q := cap (radiusSq r b s t) z x
  have a0 : 0 < c := mul_pos cp (Real.exp_pos _)
  have der : a t x ≤ c * (2*b*Q - L*Q^2) := by
    apply sub_nonneg.mp
    have d := (time C L s r b z t x).sub (reg.deriv _ tp x)
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).1 ?_
    filter_upwards [l,self_mem_nhdsWithin] with u hu ut
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hu) (sub_nonpos.mpr (le_of_lt ut))
  rw [h.equation t tp x,(h.spatial tp).nondiv] at der
  have j := lower (h.spatial tp) (R := radiusSq r b s t) (z := z) a0.le m
  have d := sl Q (kinetic (x-z)) (by
    dsimp [Q,cap,radiusSq]
    linarith [mul_nonneg bp (sub_nonneg.mpr st.le)])
  have a1 : 0 < Q := q
  have cb := mul_le_mul w (show f t x ≤ c*Q^2 from (sub_pos.mp e).le)
    ((f t).nonneg x) b0
  change c * (_ - 4*Q*_) ≤ _ at j
  linarith only [der,cb,j,mul_lt_mul_of_pos_left d a0,
    mul_le_mul_of_nonneg_left (k (x-z)) a0.le,
    mul_le_mul_of_nonneg_left u (mul_pos a0 a1).le]

end KacLandau.Expansion
end

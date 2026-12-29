import KacLandau.Initial

/-! # The supporting hyperplane of the regularized Fisher information -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

theorem integral_sq_cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (a : Integrable (fun x => f x ^ 2) μ) (b : Integrable (fun x => g x ^ 2) μ)
    (c : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t*t) +
      (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (a.mul_const _) ((c.const_mul _).mul_const _),
      ← integral_add ((a.mul_const _).fun_add ((c.const_mul _).mul_const _)) b]
    exact integral_nonneg fun x => by
      simp only [Pi.zero_apply]
      nlinarith only [sq_nonneg (f x * t + g x)]
  have k := discrim_le_zero h
  unfold discrim at k
  linarith only [k]

namespace Window

variable {γ : ℝ} (w : Window γ) (b : Offset) (P : PDF Velocity)

def tangent (v : Velocity) := -2 * b.tr P w.W v - w.W v * b.S P v

variable {P} (a : Profile P.val)
include a

theorem tangent_rap : Rapid (w.tangent b P) :=
  ((growth_const _).mul_rapid (b.tr_rap P w.W a w.W_test)).sub
    (w.W_test.g.mul_rapid (b.S_rap a))

theorem tangent_sq (v) :
    (w.tangent b P v)^2 ≤ 9216 * (w.δ⁻¹ * b.ε⁻¹) * w.total b P v := by
  have t := w.tr_W b v a
  have u := mul_le_mul_of_nonneg_right (w.W_sq v) (sq_nonneg (b.S P v))
  have g := b.g_pos P v
  have d := w.pos
  have e := b.pos
  have h : (w.W v * b.S P v)^2 ≤ w.δ⁻¹ * b.ε⁻¹ * w.K b P v := by
    rw [mul_pow,w.K_eq]
    refine u.trans ?_
    have k := mul_le_mul_of_nonneg_left (b.g_ge P v)
      (mul_nonneg (mul_nonneg (inv_pos.mpr d).le (inv_pos.mpr e).le)
        (mul_nonneg (w.U_pos v).le (sq_nonneg (b.S P v))))
    refine le_trans (le_of_eq ?_) (le_trans k (le_of_eq (by ring)))
    field_simp
  unfold tangent total
  refine (sq_diff _ _).trans ?_
  have p := mul_nonneg (mul_nonneg (inv_pos.mpr d).le (inv_pos.mpr e).le) (w.K_nn b P v)
  linarith only [t,h,p]

variable {Q : PDF Velocity} {p : Velocity → Vec} (u : InitialScore γ Q p)
include u

omit a u in
theorem convex (v) :
    w.I b P v ≤ infoDensity γ Q p v + w.tangent b P v * (P v - Q v) +
    2 * (w.W v * b.e P v + b.tr P w.W v * P v) -
    2 * (Q v * b.tr P w.W v + ∑ i, Q v * p v i * (w.W v * b.p P i v)) := by
  have h : 2 * (∑ i, Q v * p v i * (w.W v * b.p P i v)) ≤
      Q v * w.W v * (vecSq (p v) + b.S P v) := by
    rw [vecSq,Offset.S,← sum_add_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (mul_nonneg (Q.nonneg v) (w.W_pos v).le)
      (sq_nonneg (p v i - b.p P i v))]
  have m := mul_le_mul_of_nonneg_right (w.W_le v) (mul_nonneg (Q.nonneg v) (vecSq_nn (p v)))
  have e := mul_nonneg (mul_nonneg b.pos.le (w.W_pos v).le) (b.S_nn P v)
  unfold I infoDensity tangent Offset.e Offset.g
  linarith only [h,m,e]

theorem tangent_le :
    (∫ v, w.I b P v) ≤ information γ Q p + ∫ v, w.tangent b P v * (P v - Q v) := by
  have n := ((b.zero_tr P w.W a w.W_test).smul 2).sub
    ((u.ibp (F := fun i x => w.W x * b.p P i x)
      (fun i => w.W_test.mul_short (b.p_short i a))).smul 2)
  have z := (w.tangent_rap b a).left_int (P.int.sub' Q.int)
  refine (n.le (w.I_int b a) (u.int.fun_add z) (fun v => ?_)).trans_eq ?_
  · have h := w.convex b (P := P) (Q := Q) (p := p) v
    rw [add_comm,← add_sub_assoc]
    exact h
  rw [integral_add u.int z]
  rfl

theorem gap_sq (i : Integrable (fun v => (P v - Q v)^2))
    (r : information γ Q p ≤ ∫ v, w.I b P v) :
    ((∫ v, w.I b P v) - information γ Q p)^2 ≤
      9216 * (w.δ⁻¹ * b.ε⁻¹) * (∫ v, w.total b P v) * ∫ v, (P v - Q v)^2 := by
  have k := (w.tangent_rap b a).sq.integrable
  have d := w.tangent_le b a u
  have t : (∫ v, w.I b P v) - information γ Q p ≤ ∫ v, w.tangent b P v * (P v - Q v) :=
    by linarith only [d]
  have j := integral_sq_cs k i ((w.tangent_rap b a).left_int (P.int.sub' Q.int))
  refine (((sq_le_sq₀ (sub_nonneg.mpr r) ((sub_nonneg.mpr r).trans t)).mpr t).trans j).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  rw [← integral_const_mul]
  exact integral_mono k ((w.total_int b a).const_mul _) (w.tangent_sq b a)

end Window
end KacLandau
end

import KacLandau.Stretch

/-! # Absorption of the two auxiliary integrals -/

noncomputable section
open MeasureTheory
namespace KacLandau

theorem NullIntegral.sub {f g : Velocity → ℝ} (h : NullIntegral f) (k : NullIntegral g) :
    NullIntegral (fun v => f v - g v) :=
  ⟨h.int.sub k.int,by rw [integral_sub h.int k.int,h.zero,k.zero,sub_zero]⟩

theorem NullIntegral.smul {f : Velocity → ℝ} (h : NullIntegral f) (r : ℝ) :
    NullIntegral (fun v => r * f v) :=
  ⟨h.int.const_mul r,by rw [integral_const_mul,h.zero,mul_zero]⟩

theorem NullIntegral.le {f g h : Velocity → ℝ} (a : NullIntegral f) (b : Integrable g)
    (c : Integrable h) (d : ∀ v, g v ≤ f v + h v) : (∫ v, g v) ≤ ∫ v, h v := by
  have t := integral_mono b (a.int.fun_add c) d
  simpa only [integral_add a.int c,a.zero,zero_add] using t

namespace Window

variable {γ : ℝ} (w : Window γ) (b : Offset) {P : PDF Velocity} (a : Profile P.val)
include a

theorem total_le :
    (∫ v, w.total b P v) ≤ 12001 * ((∫ v, w.J b P v) + ∫ v, w.L b P v) := by
  have r := (b.zero_S P w.U a w.U_test).le (w.K_int b a)
    (((w.K_int b a).const_mul (1/2)).fun_add
      (((w.J_int b a).fun_add (w.L_int b a)).const_mul (3000/(1/2)))) (by
    intro v
    have k := sq_young' (by norm_num : (0:ℝ) < 1/2) (w.K_nn b P v)
      (add_nonneg (w.J_nn b P v) (w.L_nn b P v)) (by norm_num) (w.div_US b v a)
    change w.K b P v ≤ w.K b P v + _ + (1/2 * w.K b P v + 3000/(1/2) * (w.J b P v + w.L b P v))
    linarith only [k])
  rw [integral_add ((w.K_int b a).const_mul _) (((w.J_int b a).fun_add (w.L_int b a)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add (w.J_int b a) (w.L_int b a)] at r
  unfold total
  rw [integral_add ((w.J_int b a).fun_add (w.K_int b a)) (w.L_int b a),
    integral_add (w.J_int b a) (w.K_int b a)]
  linarith only [r]

theorem L_le {δ : ℝ} (d : 0 < δ) (i : Integrable (br (momentOrder γ)) P.prob) :
    (∫ v, w.L b P v) ≤ δ * ((∫ v, w.J b P v) + ∫ v, w.L b P v) +
      1152/δ * ∫ v, br (momentOrder γ) v ∂P.prob := by
  have m : Integrable (momentDensity γ P) := P.expect_int.mp i
  have r := (b.zero_tr P w.Z a w.Z_test).le (w.L_int b a)
    ((((w.J_int b a).fun_add (w.L_int b a)).const_mul δ).fun_add (m.const_mul (1152/δ))) (by
    intro v
    have k := sq_young' d (add_nonneg (w.J_nn b P v) (w.L_nn b P v)) (momentDensity_nn γ P v)
      (by norm_num) (w.tr_Z b v a)
    change w.L b P v ≤ w.L b P v + b.tr P w.Z v * P v +
      (δ * (w.J b P v + w.L b P v) + 1152 / δ * momentDensity γ P v)
    linarith only [k])
  rw [integral_add (((w.J_int b a).fun_add (w.L_int b a)).const_mul _) (m.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (w.J_int b a) (w.L_int b a)] at r
  rw [P.expect]
  exact r

end Window

end KacLandau
end

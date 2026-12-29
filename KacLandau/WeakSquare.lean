import KacLandau.WeakPair

/-! # A distributional chain rule for the square of an H¹ function -/

noncomputable section
open MeasureTheory
namespace KacLandau.WeakPair

variable {u g φ : Velocity → ℝ} {i : Axis}

theorem mul_test (a : MemLp u 2) (d : Continuous φ) (k : HasCompactSupport φ) :
    MemLp (fun x => u x * φ x) 2 :=
  (d.memLp_of_hasCompactSupport (p := ⊤) k).mul a

theorem localized (h : WeakPartial i u g) (b : MemLp u 2) (m : MemLp g 2)
    (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    WeakPartial i (fun x => u x * φ x) (fun x => g x * φ x + u x * dx i φ x) := by
  intro w e l
  have j := h (fun x => φ x * w x) (d.mul e) k.mul_right
  have z := mul_test b d.continuous k
  have q := mul_test b (dx_bound i d k).1 (k.fderiv_apply ℝ _)
  have r := mul_test m d.continuous k
  have s : MemLp w 2 := e.continuous.memLp_of_hasCompactSupport l
  have t : MemLp (dx i w) 2 :=
    (dx_bound i e l).1.memLp_of_hasCompactSupport (l.fderiv_apply ℝ _)
  have v : (fun x => u x * dx i (fun y => φ y * w y) x) =
      fun x => u x * φ x * dx i w x + u x * dx i φ x * w x := by
    funext x
    rw [dx_mul i x (d.differentiable one_ne_zero) (e.differentiable one_ne_zero)]
    ring
  rw [v] at j
  erw [integral_add (z.integrable_mul t) (q.integrable_mul s)] at j
  simp only [add_mul]
  erw [integral_add (r.integrable_mul s) (q.integrable_mul s)]
  simp only [Pi.mul_apply, mul_assoc] at j ⊢
  linarith

theorem square (h : WeakPartial i u g) (a : Integrable u) (b : MemLp u 2) (m : MemLp g 2) :
    WeakPartial i (fun x => u x ^ 2) (fun x => 2 * u x * g x) := by
  intro φ d k
  have q := mul_test b (dx_bound i d k).1 (k.fderiv_apply ℝ _)
  have r := mul_test m d.continuous k
  have z := mul_test b d.continuous k
  have p := by_parts h (localized h b m d k) a (b.integrable_mul
    (d.continuous.memLp_of_hasCompactSupport (p := 2) k)) b m z (r.add q)
  simp only [mul_add] at p
  erw [integral_add (b.integrable_mul r) (b.integrable_mul q)] at p
  simp only [Pi.mul_apply,← mul_assoc, mul_comm (g _) (u _)] at p
  rw [show (fun x => 2 * u x * g x * φ x) = (fun x => 2 * (u x * g x * φ x)) by
    funext; ring, integral_const_mul]
  simp only [sq]
  linarith

end KacLandau.WeakPair
end

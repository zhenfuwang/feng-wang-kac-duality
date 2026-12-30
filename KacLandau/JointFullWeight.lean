import KacLandau.JointFullDivide

/-! # Compact weights for angular integrations by parts -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


structure Weight (i j : Fin n) (w : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  nn : ∀ x, 0 ≤ w x
  invariant : ∀ a b s x, w (collide i j a b s x) = w x

def Q (w f : Config n → ℝ) := ∫ x, w x * f x

abbrev X (i j : Fin n) (a b : Axis) := tangent (i,j,a,b)

theorem X_diff (i j : Fin n) (a b : Axis) (d : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (X i j a b f) := Root.Uniqueness.tangent_diff _ d

theorem X_cont (i j : Fin n) (a b : Axis) (d : ContDiff ℝ 1 f) :
    Continuous (X i j a b f) := tangent_cont _ d

theorem X_mul (i j : Fin n) (a b : Axis) (d : ContDiff ℝ 1 f) (e : ContDiff ℝ 1 g) (x) :
    X i j a b (fun y => f y * g y) x = X i j a b f x * g x + f x * X i j a b g x := by
  unfold X tangent
  rw [fderiv_fun_mul (d.differentiable one_ne_zero x) (e.differentiable one_ne_zero x)]
  simp [mul_comm,add_comm]

theorem X_rev (i j : Fin n) (a b : Axis) (f : Config n → ℝ) :
    X i j a b f = fun x => -X i j b a f x := reverse i j f b a

theorem one {k : WithTop ℕ∞} (d : ContDiff ℝ k f) (h : 1 ≤ k := by decide) :
    ContDiff ℝ 1 f := d.of_le h

namespace Weight
variable (h : Weight i j w)
include h

theorem int (c : Continuous f) : Integrable (fun x => w x * f x) :=
  (h.smooth.continuous.mul c).integrable_of_hasCompactSupport h.compact.mul_right

theorem add (c : Continuous f) (d : Continuous g) :
    Q w (fun x => f x + g x) = Q w f + Q w g := by
  simp only [Q,mul_add,integral_add (h.int c) (h.int d)]

theorem sub (c : Continuous f) (d : Continuous g) :
    Q w (fun x => f x - g x) = Q w f - Q w g := by
  simp only [Q,mul_sub,integral_sub (h.int c) (h.int d)]

omit h in
theorem scale (r : ℝ) (f : Config n → ℝ) :
    Q w (fun x => r * f x) = r * Q w f := by
  simp only [Q,mul_left_comm (w _) r,integral_const_mul]

theorem sum {α : Type} [Fintype α] {A : α → Config n → ℝ} (c : ∀ a, Continuous (A a)) :
    Q w (fun x => ∑ a, A a x) = ∑ a, Q w (A a) := by
  simp only [Q,mul_sum,integral_finsetSum _ (fun a _ => h.int (c a))]

theorem mono (c : Continuous f) (d : Continuous g) (p : ∀ x, f x ≤ g x) : Q w f ≤ Q w g :=
  integral_mono (h.int c) (h.int d) fun x => mul_le_mul_of_nonneg_left (p x) (h.nn x)

theorem pos (p : ∀ x, 0 ≤ f x) : 0 ≤ Q w f := integral_nonneg fun x => mul_nonneg (h.nn x) (p x)

theorem hit (a b : Axis) (t : ℝ) (c : Continuous f) :
    Q w (fun x => f (collide i j a b t x)) = Q w f := by
  simpa only [Q,h.invariant] using mp_int (collide_mp i j a b t) (h.int c)

theorem zero (a b : Axis) (d : ContDiff ℝ 1 f) : Q w (X i j a b f) = 0 := by
  have k := angular_integral_zero (i,j,a,b) (continuous_const (y := (1:ℝ))) (fun _ _ => rfl)
    (h.smooth.mul d) h.compact.mul_right
  simp only [one_mul] at k
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) k
  exact (product (i,j,a,b) (h.smooth.differentiable one_ne_zero x) (h.invariant a b)
    (d.differentiable one_ne_zero x)).symm

end Weight

end KacLandau.JointFisher.Angular.Full
end

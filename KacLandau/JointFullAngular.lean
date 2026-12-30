import KacLandau.JointFullAlgebra

/-! # First and second angular derivatives and the cubic flux -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


abbrev Y (i j : Fin n) (a : Axis) (f : Config n → ℝ) := v i j f a
def J (i j : Fin n) (f : Config n → ℝ) (x : Config n) := ∑ a, Y i j a f x ^ 2
def K (i j : Fin n) (f : Config n → ℝ) (x : Config n) := ∑ a, J i j (Y i j a f) x
def cubic (i j : Fin n) (f : Config n → ℝ) (b : Axis) (x : Config n) :=
  J i j f x * Y i j b f x / f x

theorem Y_diff (i j : Fin n) (a : Axis) (d : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (Y i j a f) := X_diff _ _ _ _ d

theorem Y_two (i j : Fin n) (a : Axis) (d : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (Y i j a f) := tangent_two _ d

theorem Y_mul (i j : Fin n) (a : Axis) (d : ContDiff ℝ 1 f) (e : ContDiff ℝ 1 g) (x) :
    Y i j a (fun y => f y * g y) x = Y i j a f x * g x + f x * Y i j a g x :=
  X_mul _ _ _ _ d e x

theorem J_diff (i j : Fin n) (d : ContDiff ℝ 2 f) : ContDiff ℝ 1 (J i j f) :=
  ContDiff.sum fun a _ => (Y_diff i j a d).pow 2

theorem K_cont (i j : Fin n) (d : ContDiff ℝ 3 f) : Continuous (K i j f) :=
  continuous_finsetSum _ fun a _ => (J_diff _ _ (Y_two i j a d)).continuous

theorem cubic_diff (i j : Fin n) (a : Axis) (d : ContDiff ℝ 2 f) (p : ∀ x, 0 < f x) :
    ContDiff ℝ 1 (cubic i j f a) :=
  ((J_diff i j d).mul (Y_diff i j a d)).div (one d) (fun x => (p x).ne')

theorem Q_J (h : Weight i j w) (d : ContDiff ℝ 2 f) : Q w (J i j f) = E i j w f :=
  h.sum (A := fun a x => Y i j a f x ^ 2) fun a => (Y_diff i j a d).continuous.pow 2

theorem Q_K (h : Weight i j w) (d : ContDiff ℝ 3 f) :
    Q w (K i j f) = ∑ a, E i j w (v i j f a) := by
  unfold K
  rw [h.sum (A := fun a => J i j (Y i j a f)) (fun a =>
    (J_diff i j (Y_two _ _ _ d)).continuous)]
  exact sum_congr rfl fun a _ => Q_J h (Y_two _ _ a d)

theorem Y_J (i j : Fin n) (b : Axis) (d : ContDiff ℝ 2 f) (x : Config n) :
    Y i j b (J i j f) x =
      ∑ a, 2 * (Y i j b (Y i j a f) x * Y i j a f x) := by
  let A (a : Axis) (y) := Y i j a f y * Y i j a f y
  have m (a) := Y_diff i j a d
  have l : Y i j b (J i j f) x = ∑ a, Y i j b (A a) x := by
    rw [show J i j f = fun y => ∑ a, A a y by funext y; simp [J,A,sq]]
    unfold Y v tangent
    rw [fderiv_fun_sum (A := A) (fun a _ =>
      ((m a).mul (m a)).differentiable one_ne_zero x)]
    simp
  rw [l]
  refine sum_congr rfl fun a _ => ?_
  unfold A
  rw [Y_mul _ _ _ (m a) (m a)]
  ring

theorem Y_cubic (i j : Fin n) (b : Axis) (d : ContDiff ℝ 2 f) (p : ∀ x, 0 < f x)
    (x : Config n) :
    let u := (f x)⁻¹
    let g (a) := Y i j a f x
    let H (a k) := Y i j k (Y i j a f) x
    Y i j b (cubic i j f b) x =
      2 * u * (∑ a, H a b * (g a * g b)) + u * H b b * size g - u ^ 2 * g b ^ 2 * size g := by
  have e : (fun y => f y * cubic i j f b y) = (fun y => J i j f y * Y i j b f y) := by
    funext y
    rw [cubic,mul_div_cancel₀ _ (p y).ne']
  have m := congrArg (fun A => Y i j b A x) e
  dsimp only at m ⊢
  rw [Y_mul _ _ _ (one d) (cubic_diff _ _ _ d p),Y_mul _ _ _ (J_diff _ _ d)
    (Y_diff _ _ _ d),Y_J _ _ _ d,← mul_sum] at m
  have z := (p x).ne'
  rw [cubic] at m
  simp only [← mul_assoc,← sum_mul]
  change _ = _ + _ * J i j f x - _ * J i j f x
  field_simp
  field_simp at m
  linear_combination m

end KacLandau.JointFisher.Angular.Full
end

import KacLandau.JointFullVariation

/-! # Integrated angular loss with ordered particle and axis labels -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier


def lossOf (γ ε : ℝ) (χ : ℝ → ℝ) (f : Config n → ℝ) (l : Label n) (x : Config n) :=
  f x * localLoss (Barrier.rate γ ε χ l) l (potential f) x

variable (s : Frequency γ ε χ n) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x)
include s d p

theorem lossOf_cont (l : Label n) : Continuous (lossOf γ ε χ f l) :=
  d.continuous.mul (local_cont _ (one (s.smooth l.1 l.2.1)) l ((log_diff d p).of_le (by decide)))

theorem sum_lossOf (h : ∀ i j, Weight i j w) (e : ∀ i j, EvenPair i j f) :
    0 ≤ ∑ l, Q w (lossOf γ ε χ f l) := by
  rw [Fintype.sum_prod_type]
  refine sum_nonneg fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_nonneg fun j _ => ?_
  let q := rateAt γ ε χ i j
  let A (a b : Axis) := lossOf γ ε χ f (i,j,a,b)
  have y (a b : Axis) : A b a = A a b := by
    funext x
    change f x * localLoss q (i,j,b,a) (potential f) x = f x * localLoss q (i,j,a,b) (potential f) x
    unfold localLoss
    simp only [form,reverse i j (potential f) a b,mul_neg,dir,fderiv_fun_neg,
      _root_.neg_apply,neg_mul,neg_neg]
  have g (a : Axis) : 0 ≤ Q w (A a a) := by
    have t : tangent (i,j,a,a) (potential f) = fun _ => 0 := by funext; simp [tangent,firstV]
    simp [A,Q,lossOf,localLoss,form,dir,t]
  have m := rate_nonneg s (h i j) (e i j) d p
  have u : lossAt γ ε χ i j f = fun x => ∑ a, A (axis a).1 (axis a).2 x := by
    funext x
    simp only [lossAt,mul_sum]
    rfl
  rw [u,(h i j).sum (A := fun a => A (axis a).1 (axis a).2) (fun a => lossOf_cont s d p _)] at m
  rw [Fintype.sum_prod_type]
  change 0 ≤ ∑ a, ∑ b, Q w (A a b)
  simp only [Axis,Fin.sum_univ_three,show axis 0 = (1,2) by rfl,
    show axis 1 = (2,0) by rfl,show axis 2 = (0,1) by rfl,
    y 0 1,y 1 2,y 2 0] at m ⊢
  linarith only [m,g 0,g 1,g 2]

def field (γ ε : ℝ) (χ : ℝ → ℝ) (f : Config n → ℝ) (l : Label n) :=
  fun x => Barrier.rate γ ε χ l x * tangent l f x

omit p in
theorem field_diff (l : Label n) : ContDiff ℝ 2 (field γ ε χ f l) :=
  (s.smooth l.1 l.2.1).mul (tangent_two l d)

theorem field_loss (l : Label n) (x : Config n) :
    variation (potential f) (tangent l (field γ ε χ f l)) x =
      tangent l (variation (potential f) (field γ ε χ f l)) x - 2 * lossOf γ ε χ f l x := by
  let B := field γ ε χ (potential f) l
  have k : field γ ε χ f l = fun y => f y * B y := by
    funext y; unfold B field tangent; rw [log_derivative d p]; ring
  have m := score_factor d p (one (field_diff s (log_diff d p) l))
    (tangent l (potential f)) x
  rw [← k,← congrFun k x] at m
  rw [tangent_variation l ((log_diff d p).of_le (by decide)).contDiffAt
    (field_diff s d l).contDiffAt,m]
  unfold lossOf localLoss field
  ring

end KacLandau.JointFisher.Angular.Full
end

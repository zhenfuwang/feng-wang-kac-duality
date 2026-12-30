import KacLandau.JointFullHeat

/-! # Fisher variation localized by an arbitrary invariant energy weight -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier


variable (s : Frequency γ ε χ n) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x)

def spinTerm (γ ε : ℝ) (χ : ℝ → ℝ) (f : Config n → ℝ) (l : Label n) :=
  tangent l (field γ ε χ f l)

include s d

theorem spin_diff (l : Label n) : ContDiff ℝ 1 (spinTerm γ ε χ f l) :=
  Root.Uniqueness.tangent_diff _ (field_diff s d _)

theorem regularized_eq :
    regularized γ ε χ n f = fun x => (∑ l, spinTerm γ ε χ f l x) + ε * laplacian f x := by
  funext x
  have c := d.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)
  rw [regularized_angular _ _ _ c]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have k : ContDiff ℝ 1 (Barrier.rate γ ε χ l) := one (s.smooth _ _)
  unfold spinTerm field
  rw [Root.tangent_invariant l k (invariant _ _ _ _ _ _ _)
    (Root.Uniqueness.tangent_diff l c),Root.Uniqueness.twice_tangent _ c,← angular_eq _ _ _ c]
  unfold Barrier.rate; ring

theorem reg_diff : ContDiff ℝ 1 (regularized γ ε χ n f) := by
  rw [regularized_eq s d]
  exact (ContDiff.sum fun _ _ => spin_diff s d _).add (contDiff_const.mul (lap_diff d))

include p

theorem spin_Q (l : Label n) (h : Weight l.1 l.2.1 w) :
    Q w (variation (potential f) (spinTerm γ ε χ f l)) = -(2 * Q w (lossOf γ ε χ f l)) := by
  let A := variation (potential f) (field γ ε χ f l)
  have k : ContDiff ℝ 1 A := variation_diff ((log_diff d p).of_le (by decide)) (field_diff s d l)
  have y : variation (potential f) (spinTerm γ ε χ f l) =
      fun x => tangent l A x - 2 * lossOf γ ε χ f l x := funext (field_loss s d p l)
  rw [y,h.sub (f := tangent l A) (g := fun x => 2 * lossOf γ ε χ f l x)
    (tangent_cont l k) (continuous_const.mul (lossOf_cont s d p l)),Weight.scale]
  have u : Q w (tangent l A) = 0 := h.zero l.2.2.1 l.2.2.2 k
  rw [u,zero_sub]

theorem local_regularized (e : ∀ i j, EvenPair i j f) (t : 0 ≤ ε)
    (h : ∀ i j, Weight i j w) (k : HasCompactSupport w) (u : ContDiff ℝ 2 w)
    (b : ∀ x, 0 ≤ w x) :
    Q w (variation (potential f) (regularized γ ε χ n f)) ≤
      ε * (∫ x, fisher f x * laplacian w x) := by
  let H := variation (potential f) (laplacian f)
  let V (l) := variation (potential f) (spinTerm γ ε χ f l)
  have a := one (log_diff d p)
  have z : Continuous H := variation_cont a (lap_diff d)
  have m (l) : Continuous (V l) := variation_cont a (spin_diff s d l)
  have v : variation (potential f) (regularized γ ε χ n f) = fun x =>
      (∑ l, V l x) + ε * H x := by
    funext x
    rw [regularized_eq s d]
    refine Eq.trans (variation_add (potential f) (g := fun x => ∑ l, spinTerm γ ε χ f l x)
      (w := fun x => ε * laplacian f x) (ContDiff.sum fun _ _ => spin_diff s d _)
      (contDiff_const.mul (lap_diff d)) x) ?_
    exact congrArg₂ (· + ·) (variation_sums (potential f) (spin_diff s d) x)
      (variation_scale (potential f) (lap_diff d) ε x)
  have q (g : Config n → ℝ) (c : Continuous g) :
      Integrable (fun x => w x * g x) :=
    (u.continuous.mul c).integrable_of_hasCompactSupport k.mul_right
  have y : Q w H ≤ ∫ x, fisher f x * laplacian w x :=
    (integral_mono (q _ z) (q _ (laplacian_cont (fisher_diff d p)))
      (fun x => mul_le_mul_of_nonneg_left (heat_le d p x) (b x))).trans_eq
      (laplacian_symmetry u (fisher_diff d p) k)
  rw [v,Q]
  simp only [mul_add,mul_left_comm (w _) ε,mul_sum]
  rw [integral_add (integrable_finsetSum _ (fun l _ => q _ (m l))) ((q _ z).const_mul ε),
      integral_finsetSum _ (fun l _ => q _ (m l)),integral_const_mul]
  refine add_le_of_nonpos_of_le ?_ (mul_le_mul_of_nonneg_left y t)
  change (∑ l, Q w (V l)) ≤ _
  unfold V
  simp_rw [fun l => spin_Q s d p l (h _ _)]
  rw [sum_neg_distrib,← mul_sum]
  exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sum_lossOf s d p h e))

end KacLandau.JointFisher.Angular.Full
end

import KacLandau.JointFullLog

/-! # Integrated logarithmic angular coercivity for even densities -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


/-- The angular Hessian of the log density controls its angular gradient
with coefficient 5/2 under every nonnegative compact invariant weight. -/
theorem coercive (h : Weight i j w) (r : i ≠ j) (e : EvenPair i j f)
    (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) :
    5 * Q w (fun x => f x * J i j (potential f) x) ≤
      2 * Q w (fun x => f x * K i j (potential f) x) := by
  let A := fun x => f x * K i j (potential f) x
  let G (b) := Y i j b (cubic i j (root f) b)
  have b := root_diff d p
  have z := b.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)
  have g (k) := cubic_diff i j k z (root_pos p)
  have c (k) : Continuous (G k) := X_cont _ _ _ _ (g k)
  have a : Continuous A := d.continuous.mul (K_cont _ _ (log_diff d p))
  have l : Q w (fun x => ∑ k, G k x) = 0 := by
    rw [h.sum c]
    exact sum_eq_zero fun k _ => h.zero _ _ (g k)
  have m := h.mono (f := fun x => 5 * K i j (root f) x)
    (g := fun x => 2 * A x + 4 * (∑ k, G k x))
    (continuous_const.mul (K_cont _ _ b))
    ((continuous_const.mul a).add (continuous_const.mul (continuous_finsetSum _ fun k _ => c k)))
    (second_square i j d p)
  rw [h.add (f := fun x => 2 * A x) (g := fun x => 4 * ∑ k, G k x)
    (continuous_const.mul a) (continuous_const.mul (continuous_finsetSum _ fun k _ => c k)),
    Weight.scale,Weight.scale,Weight.scale,l,mul_zero,add_zero,Q_K h b] at m
  have t := spectral h r b (show EvenPair i j (root f) by intro x; simp only [root,e x])
  simp only [first_square i j d p]
  rw [Weight.scale,Q_J h z]
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 5)).trans m

def balance (γ : ℝ) (i j : Fin n) (f : Config n → ℝ) (x : Config n) :=
  2 * (f x * K i j (potential f) x) - (γ^2/2) * (f x * J i j (potential f) x)

theorem balance_cont (γ : ℝ) (i j : Fin n) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) :
    Continuous (balance γ i j f) := by
  have l := log_diff d p
  exact (continuous_const.mul (d.continuous.mul (K_cont _ _ l))).sub
    (continuous_const.mul (d.continuous.mul (J_diff _ _ (l.of_le (by decide))).continuous))

theorem angular_nonneg {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Weight i j w) (r : i ≠ j) (e : EvenPair i j f)
    (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) :
    0 ≤ Q w (balance γ i j f) := by
  have l := log_diff d p
  unfold balance
  rw [h.sub (f := fun x => 2 * (f x * K i j (potential f) x))
    (g := fun x => (γ^2/2) * (f x * J i j (potential f) x))
    (continuous_const.mul (d.continuous.mul (K_cont _ _ l)))
    (continuous_const.mul (d.continuous.mul (J_diff _ _ (l.of_le (by decide))).continuous)),
    Weight.scale,Weight.scale,sub_nonneg]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : γ^2 / 2 ≤ 5)
    (h.pos fun x => mul_nonneg (p x).le
      (sum_nonneg fun _ _ => sq_nonneg _))).trans (coercive h r e d p)

end KacLandau.JointFisher.Angular.Full
end

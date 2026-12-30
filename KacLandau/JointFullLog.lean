import KacLandau.JointFullAngular

/-! # Nonlinear angular estimate for positive densities -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def root (f : Config n → ℝ) := fun x => √(f x)

variable (i j : Fin n) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x)

theorem root_sq (p : ∀ x, 0 < f x) (x) : root f x ^ 2 = f x := Real.sq_sqrt (p x).le

theorem root_pos (p : ∀ x, 0 < f x) (x) : 0 < root f x := Real.sqrt_pos.mpr (p x)

include d p

theorem root_diff : ContDiff ℝ 3 (root f) := d.sqrt (fun x => (p x).ne')

theorem first_log (a : Axis) (x : Config n) :
    Y i j a (potential f) x = 2 * Y i j a (root f) x / root f x := by
  have e : (fun y => root f y * root f y) = f := funext fun y => by rw [← sq,root_sq p]
  have m := Y_mul i j a (one (root_diff d p)) (one (root_diff d p)) x
  rw [e] at m
  have k : Y i j a f x = f x * Y i j a (potential f) x := log_derivative d p x _
  rw [k,← root_sq p] at m
  apply (eq_div_iff (root_pos p x).ne').mpr
  exact mul_left_cancel₀ (root_pos p x).ne' (by linear_combination m)

theorem second_log (a b : Axis) (x : Config n) :
    root f x * Y i j b (Y i j a (potential f)) x =
      2 * (Y i j b (Y i j a (root f)) x -
        (root f x)⁻¹ * (Y i j a (root f) x * Y i j b (root f) x)) := by
  have e : (fun y => root f y * Y i j a (potential f) y) =
      fun y => 2 * Y i j a (root f) y := by
    funext y
    rw [first_log i j d p,mul_div_cancel₀ _ (root_pos p y).ne']
  have m := Y_mul i j b (one (root_diff d p)) (one (Y_two i j a (log_diff d p))) x
  have k : Y i j b (fun y => 2 * Y i j a (root f) y) x =
      2 * Y i j b (Y i j a (root f)) x := by
    change fderiv ℝ (fun y => 2 * Y i j a (root f) y) x (firstV (i,j,(axis b).1,(axis b).2) x) = _
    rw [fderiv_const_mul ((Y_two i j a (root_diff d p)).differentiable (by decide) x)]
    rfl
  rw [e,k,first_log i j d p] at m
  linear_combination -m

theorem first_square (x : Config n) :
    f x * J i j (potential f) x = 4 * J i j (root f) x := by
  simp only [J,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [first_log i j d p,← root_sq p,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ (root_pos p x).ne')]
  ring

theorem second_square (x : Config n) :
    5 * K i j (root f) x ≤ 2 * (f x * K i j (potential f) x) +
      4 * (∑ b, Y i j b (cubic i j (root f) b) x) := by
  let A (a : Axis) := Y i j a (root f) x
  let H (a b : Axis) := Y i j b (Y i j a (root f)) x
  have m (a b : Axis) : f x * (Y i j b (Y i j a (potential f)) x)^2 =
      4 * (H a b - (root f x)⁻¹ * (A a * A b)) ^ 2 := by
    rw [← root_sq p,← mul_pow,second_log i j d p,mul_pow]
    norm_num [A,H]
  have k : f x * K i j (potential f) x =
      4 * (∑ a, ∑ b, (H a b - (root f x)⁻¹ * (A a * A b)) ^ 2) := by
    simp only [K,J,mul_sum,m]
  rw [k,← mul_assoc (2:ℝ),show (2:ℝ) * 4 = 8 by norm_num]
  simp only [Y_cubic i j _ ((root_diff d p).of_le (by decide)) (root_pos p)]
  exact transform_sq A H

end KacLandau.JointFisher.Angular.Full
end

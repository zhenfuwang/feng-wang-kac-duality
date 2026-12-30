import KacLandau.JointFullCoercivity

/-! # Radial and angular components of the Cartesian gradient -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def cross (z : Velocity) (u : Axis → ℝ) (k : Axis) :=
  z (axis k).1 * u (axis k).2 - z (axis k).2 * u (axis k).1

theorem lagrange (z : Velocity) (u : Axis → ℝ) :
    (∑ k, cross z u k ^ 2) + (∑ a, z a * u a)^2 = ‖z‖ ^ 2 * (∑ a, u a ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [cross,axis,Axis,Fin.sum_univ_three]
  ring

theorem radial (z : Velocity) (u : Axis → ℝ) (s : ℝ) :
    (∑ k, cross z u k ^ 2) - s^2 / 4 ≤
      ∑ a, (‖z‖ ^ 2 * u a ^ 2 + s * (z a * u a)) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [lagrange z u,sq_nonneg ((∑ a, z a * u a) + s / 2)]

def grad (f : Config n → ℝ) (x : Config n) (i : Fin n) (a : Axis) :=
  dir (unit (i,a)) f x

theorem Y_grad (i j : Fin n) (k : Axis) (f : Config n → ℝ) (x : Config n) :
    Y i j k f x = (cross (z i j x) (grad f x i) k - cross (z i j x) (grad f x j) k) / 2 := by
  have e (a : Axis) : kick i j (basis a) = unit (i,a) - unit (j,a) := rfl
  change fderiv ℝ f x (kick i j ((1/2:ℝ) • spin (axis k).1 (axis k).2 (z i j x))) = _
  simp only [spin,map_smul,map_sub,e,smul_eq_mul,cross,grad,dir]
  ring

theorem cross_le (i j : Fin n) (f : Config n → ℝ) (x : Config n) :
    2 * J i j f x ≤ (∑ k, cross (z i j x) (grad f x i) k ^ 2) +
      (∑ k, cross (z i j x) (grad f x j) k ^ 2) := by
  rw [J,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Y_grad]
  linarith only [sq_nonneg (cross (z i j x) (grad f x i) k + cross (z i j x) (grad f x j) k)]

def slot (γ : ℝ) (i j : Fin n) (f : Config n → ℝ) (x : Config n) (k : Fin n) :=
  ∑ a, grad f x k a * grad (fun y => power i j γ y * f y) x k a

theorem scaled_partial (γ : ℝ) (i j : Fin n) {x : Config n}
    (e : z i j x ≠ 0) (d : ContDiff ℝ 1 f) (k : Fin n) :
    ‖z i j x‖ ^ 2 * slot γ i j f x k = power i j γ x *
    ∑ a, (‖z i j x‖ ^ 2 * grad f x k a ^ 2 +
      (γ * dz i j k * f x) * (z i j x a * grad f x k a)) := by
  rw [slot,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := power_derivative i j γ e k a
  unfold grad dir
  unfold dir at h
  rw [fderiv_fun_mul (power_diff i j γ e) (d.differentiable one_ne_zero x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,h]
  have t := norm_ne_zero_iff.mpr e
  field_simp

end KacLandau.JointFisher.Angular.Full
end

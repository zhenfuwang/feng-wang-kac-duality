import KacLandau.MomentCut
import KacLandau.SmoothKernel

/-! # A class of test functions for the Landau equation -/

noncomputable section
open MeasureTheory
namespace KacLandau

/-- A twice differentiable test with polynomial bounds, through second order. -/
structure WeightTest (W : Velocity → ℝ) : Prop where
  d : Differentiable ℝ W
  d₁ : ∀ i, Differentiable ℝ (dx i W)
  g : Growth W
  g₁ : ∀ i, Growth (dx i W)
  g₂ : ∀ i j, Growth (dx i (dx j W))

def second (W : Velocity → ℝ) (v : Velocity) : Mat := fun i j => dx i (dx j W) v

theorem dx_comp_scalar {W : Velocity → ℝ} {g : ℝ → ℝ} {v : Velocity} {p : ℝ}
    (h : HasDerivAt g p (W v)) (d : Differentiable ℝ W) (i : Axis) :
    dx i (fun x => g (W x)) v = p * dx i W v := by
  change fderiv ℝ (g ∘ W) v (basis i) = _
  rw [(h.comp_hasFDerivAt v (d v).hasFDerivAt).fderiv]
  rfl

namespace MomentCut

variable (c : MomentCut) (i j : Axis) (v : Velocity)

def W (v : Velocity) := c.value (size v)
def F (v : Velocity) := c.slope (size v)
def G (v : Velocity) := c.bend (size v)

theorem W_pos : 0 < c.W v := c.value_pos (size_ge _)
theorem F_pos : 0 < c.F v := c.slope_pos (size_pos _)
theorem G_pos : 0 < c.G v := c.bend_pos (size_pos _)

theorem W_cap : c.W v ≤ (c.d⁻¹) ^ c.q * size v := by
  rw [mul_comm]
  exact (c.value_bounds (size_ge v)).1.trans
    (mul_le_mul_of_nonneg_left (c.slope_cap (size_pos _)) (size_pos _).le)

theorem W_high : c.W v ≤ br (2 * (c.q+1)) v := by
  rw [br,show 2*(c.q+1)/2 = c.q+1 by ring,Real.rpow_add_one (size_pos _).ne',mul_comm]
  exact (c.value_bounds (size_ge v)).1.trans
    (mul_le_mul_of_nonneg_left (c.slope_le (size_pos _)) (size_pos _).le)

theorem dW : Differentiable ℝ c.W :=
  fun x => (c.value_deriv (size_pos x)).differentiableAt.comp x (size_diff x)

theorem dF : Differentiable ℝ c.F :=
  fun x => (c.slope_deriv (size_pos x)).differentiableAt.comp x (size_diff x)

theorem dx_W : dx i c.W v = 2 * c.F v * v i := by
  unfold W F
  rw [dx_comp_scalar (c.value_deriv (size_pos v)) size_diff,dx_size]
  ring

theorem dx_F : dx i c.F v = 2 * c.G v * v i := by
  unfold F G
  rw [dx_comp_scalar (c.slope_deriv (size_pos v)) size_diff,dx_size]
  ring

theorem d_dx_W : Differentiable ℝ (dx i c.W) := by
  rw [show dx i c.W = _ from funext (c.dx_W i)]
  exact ((differentiable_const _).mul c.dF).mul (axis_diff i)

theorem dx_dx_W :
    dx i (dx j c.W) v = 2 * c.F v * delta j i + 4 * c.G v * v i * v j := by
  rw [show dx j c.W = _ from funext (c.dx_W j),
    dx_mul _ _ (show Differentiable ℝ (fun x => 2 * c.F x) from
      (differentiable_const _).mul c.dF) (axis_diff j),dx_coord,dx_const_mul _ _ _ c.dF,c.dx_F]
  ring

@[fun_prop] theorem growth_W : Growth c.W :=
  ((growth_const ((c.d⁻¹)^c.q)).mul growth_size).major c.dW.continuous fun x => by
    rw [Real.norm_of_nonneg (c.W_pos x).le]
    exact (c.W_cap _).trans (le_abs_self _)

@[fun_prop] theorem growth_F : Growth c.F :=
  Growth.of_bound c.dF.continuous (C := (c.d⁻¹)^c.q) fun x => by
    rw [Real.norm_of_nonneg (c.F_pos x).le]
    exact c.slope_cap (size_pos _)

@[fun_prop] theorem growth_G : Growth c.G := by
  have d : Growth (fun x => size x * (1 + c.d * size x)) := by fun_prop
  have i := d.inv zero_lt_one fun x => one_le_mul_of_one_le_of_one_le (size_ge _)
    (le_add_of_nonneg_right (mul_nonneg c.pos.le (size_pos _).le))
  unfold G bend
  simpa only [div_eq_mul_inv,F] using ((growth_const c.q).mul c.growth_F).mul i

theorem valid : WeightTest c.W := by
  refine ⟨c.dW,c.d_dx_W,c.growth_W,fun i => ?_,fun i j => ?_⟩
  · rw [show dx i c.W = _ from funext (c.dx_W i)]
    exact ((growth_const _).mul c.growth_F).mul (axis_growth _)
  rw [show dx i (dx j c.W) = _ from funext (c.dx_dx_W i j)]
  exact (((growth_const _).mul c.growth_F).mul (growth_const _)).add
    ((((growth_const _).mul c.growth_G).mul (axis_growth _)).mul (axis_growth _))

end MomentCut
end KacLandau
end

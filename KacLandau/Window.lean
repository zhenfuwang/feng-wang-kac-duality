import KacLandau.Orders

/-! # Smooth bounded approximations of polynomial weights -/

noncomputable section
namespace KacLandau

theorem diff_quot {f g : Velocity → ℝ} (h : Differentiable ℝ f) (d : Differentiable ℝ g)
    (p : ∀ v, g v ≠ 0) : Differentiable ℝ (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact h.mul (d.inv p)

def tilt (i : Axis) (x : Velocity) := x i / size x

theorem tilt_le (i x) : |tilt i x| ≤ 1 := by
  rw [tilt,abs_div,abs_of_pos (size_pos _),div_le_one (size_pos _)]
  exact (axis_bound x i).trans (norm_le_size _)

@[fun_prop] theorem tilt_diff (i) : Differentiable ℝ (tilt i) :=
  diff_quot (axis_diff i) size_diff fun x => (size_pos x).ne'

theorem dx_tilt (i j x) :
    dx i (tilt j) x = delta j i / size x - 2 * tilt i x * tilt j x := by
  unfold tilt
  rw [dx_div _ _ (axis_diff j) size_diff (fun v => (size_pos v).ne'),dx_coord,dx_size]
  ring

theorem dx_tilt_le (i j x) : |dx i (tilt j) x| ≤ 3 := by
  rw [dx_tilt]
  rw [show (3:ℝ) = 1 + 2 by norm_num]
  refine (abs_sub _ _).trans ?_
  apply add_le_add
  · rw [abs_div,abs_of_pos (size_pos _),div_le_one (size_pos _)]
    exact (delta_le _ _).trans (size_ge _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) (tilt_le _ _)).trans
    (mul_le_of_le_one_right (by norm_num) (tilt_le _ _))

theorem dx_br' (p i x) : dx i (br p) x = p * br p x * tilt i x := by
  rw [dx_br,br_sub,br_two,tilt]
  ring

structure Window (γ : ℝ) where
  lo : -3 ≤ γ
  hi : γ ≤ 1
  δ : ℝ
  pos : 0 < δ

namespace Window

variable {γ : ℝ} (w : Window γ) (p : ℝ) (i j : Axis) (x : Velocity)

def den (x : Velocity) := 1 + w.δ * br 8 x
def Y (p : ℝ) (x : Velocity) := br p x / w.den x
def sat (x : Velocity) := w.δ * br 8 x / w.den x
def slope (p : ℝ) (i : Axis) (x : Velocity) := (p - 8*w.sat x) * tilt i x

theorem den_ge : 1 ≤ w.den x := le_add_of_nonneg_right (mul_pos w.pos (br_pos _ _)).le
theorem den_pos : 0 < w.den x := zero_lt_one.trans_le (w.den_ge _)
theorem Y_pos : 0 < w.Y p x := div_pos (br_pos _ _) (w.den_pos _)
theorem sat_pos : 0 < w.sat x := div_pos (mul_pos w.pos (br_pos _ _)) (w.den_pos _)
theorem sat_le : w.sat x ≤ 1 :=
  (div_le_one (w.den_pos _)).mpr (le_add_of_nonneg_left zero_le_one)

@[fun_prop] theorem den_diff : Differentiable ℝ w.den :=
  (differentiable_const _).add ((differentiable_const _).fun_mul (br_diff _))
@[fun_prop] theorem Y_diff : Differentiable ℝ (w.Y p) :=
  diff_quot (br_diff _) w.den_diff fun v => (w.den_pos v).ne'
@[fun_prop] theorem sat_diff : Differentiable ℝ w.sat :=
  diff_quot ((differentiable_const _).fun_mul (br_diff _)) w.den_diff fun v => (w.den_pos v).ne'
@[fun_prop] theorem slope_diff : Differentiable ℝ (w.slope p i) :=
  ((differentiable_const _).fun_sub ((differentiable_const _).fun_mul w.sat_diff)).mul (tilt_diff _)

theorem dx_den : dx i w.den x = w.δ * (8 * br 8 x * tilt i x) := by
  unfold den
  rw [dx_add _ _ (differentiable_const _) ((differentiable_const _).fun_mul (br_diff _)),
    dx_const,zero_add,dx_const_mul _ _ _ (br_diff _),dx_br']

theorem dx_Y : dx i (w.Y p) x = w.Y p x * w.slope p i x := by
  unfold Y slope sat
  rw [dx_div _ _ (br_diff _) w.den_diff (fun v => (w.den_pos v).ne'),w.dx_den,dx_br']
  ring

theorem dx_sat : dx i w.sat x = 8 * w.sat x * (1 - w.sat x) * tilt i x := by
  unfold sat
  rw [dx_div _ _ ((differentiable_const _).fun_mul (br_diff _)) w.den_diff
    (fun v => (w.den_pos v).ne'),w.dx_den,dx_const_mul _ _ _ (br_diff _),dx_br']
  ring

theorem dx_slope :
    dx i (w.slope p j) x =
      (p - 8*w.sat x) * dx i (tilt j) x + tilt j x * (0 - 8*dx i w.sat x) := by
  unfold slope
  rw [dx_mul _ _ ((differentiable_const _).fun_sub ((differentiable_const _).fun_mul w.sat_diff))
    (tilt_diff _),dx_sub _ _ (differentiable_const _) ((differentiable_const _).fun_mul w.sat_diff),
    dx_const,dx_const_mul _ _ _ w.sat_diff]

theorem dx_dx_Y : dx i (dx j (w.Y p)) x =
    w.Y p x * dx i (w.slope p j) x + w.slope p j x * (w.Y p x * w.slope p i x) := by
  rw [show dx j (w.Y p) = _ from funext (w.dx_Y p j),
    dx_mul _ _ (w.Y_diff _) (w.slope_diff _ _), w.dx_Y]

theorem Y_le : w.Y p x ≤ br p x :=
  div_le_self (br_pos _ _).le (w.den_ge _)

theorem dY_diff : Differentiable ℝ (dx i (w.Y p)) := by
  rw [show dx i (w.Y p) = _ from funext (w.dx_Y p i)]
  exact (w.Y_diff _).mul (w.slope_diff _ _)

theorem Y_growth : Growth (w.Y p) :=
  (br_growth p).major (w.Y_diff _).continuous fun v => by
    rw [Real.norm_of_nonneg (w.Y_pos _ _).le, Real.norm_of_nonneg (br_pos _ _).le]
    exact w.Y_le _ _

theorem valid : WeightTest (w.Y p) := by
  have a : Growth w.sat := Growth.of_bound w.sat_diff.continuous (C := 1) fun v => by
    rw [Real.norm_of_nonneg (w.sat_pos _).le]; exact w.sat_le _
  have b (i) : Growth (tilt i) :=
    Growth.of_bound (tilt_diff i).continuous fun v => tilt_le i v
  have c (i) : Growth (w.slope p i) :=
    ((growth_const p).sub ((growth_const _).mul a)).mul (b i)
  refine ⟨w.Y_diff p,w.dY_diff p,w.Y_growth p,fun i => ?_,fun i j => ?_⟩
  · rw [show dx i (w.Y p) = _ from funext (w.dx_Y p i)]
    exact (w.Y_growth p).mul (c i)
  have d : Growth (dx i w.sat) := by
    rw [show dx i w.sat = _ from funext (w.dx_sat i)]
    exact (((growth_const _).mul a).mul ((growth_const _).sub a)).mul (b _)
  have e : Growth (dx i (tilt j)) := by
    rw [show dx i (tilt j) = _ from funext (dx_tilt i j)]
    simp only [div_eq_mul_inv]
    exact ((growth_const _).mul (growth_size.inv zero_lt_one size_ge)).sub
      (((growth_const _).mul (b i)).mul (b j))
  have h : Growth (dx i (w.slope p j)) := by
    rw [show dx i (w.slope p j) = _ from funext (w.dx_slope p i j)]
    exact (((growth_const _).sub ((growth_const _).mul a)).mul e).add
      ((b j).mul ((growth_const _).sub ((growth_const _).mul d)))
  rw [show dx i (dx j (w.Y p)) = _ from funext (w.dx_dx_Y p i j)]
  exact ((w.Y_growth _).mul h).add ((c j).mul ((w.Y_growth _).mul (c i)))

theorem dx_sat_le : |dx i w.sat x| ≤ 8 := by
  rw [w.dx_sat,abs_mul,abs_mul,abs_mul,abs_of_pos (w.sat_pos _),
    abs_of_nonneg (sub_nonneg.mpr (w.sat_le _)),abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have a := w.sat_pos x
  have b := sub_nonneg.mpr (w.sat_le x)
  exact (mul_le_of_le_one_right (by positivity) (tilt_le _ _)).trans
    ((mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_of_le_one_right (by norm_num) (w.sat_le _)))

variable {p}

theorem coeff_le (a : 0 ≤ p) (b : p ≤ 8) : |p - 8*w.sat x| ≤ 8 := by
  have := w.sat_pos x
  have := w.sat_le x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slope_le (a : 0 ≤ p) (b : p ≤ 8) : |w.slope p i x| ≤ 8 := by
  rw [slope,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (tilt_le _ _)).trans (w.coeff_le x a b)

theorem dx_slope_le (a : 0 ≤ p) (b : p ≤ 8) : |dx i (w.slope p j) x| ≤ 88 := by
  rw [w.dx_slope,zero_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have h := mul_le_mul (w.coeff_le x a b) (dx_tilt_le i j x) (abs_nonneg _) (by norm_num)
  have k := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg (dx i w.sat x)))
    (tilt_le j x)
  linarith only [h,k,w.dx_sat_le i x]

theorem dx_Y_le (a : 0 ≤ p) (b : p ≤ 8) : |dx i (w.Y p) x| ≤ 8 * w.Y p x := by
  rw [w.dx_Y,abs_mul,abs_of_pos (w.Y_pos _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (w.slope_le i x a b) (w.Y_pos _ _).le

theorem dx_dx_Y_le (a : 0 ≤ p) (b : p ≤ 8) :
    |dx i (dx j (w.Y p)) x| ≤ 152 * w.Y p x := by
  rw [w.dx_dx_Y,← w.dx_Y]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (w.Y_pos _ _)]
  have h := mul_le_mul_of_nonneg_left (w.dx_slope_le i j x a b) (w.Y_pos p x).le
  have k := mul_le_mul (w.slope_le j x a b) (w.dx_Y_le i x a b) (abs_nonneg _) (by norm_num)
  linarith only [h,k]

end Window
end KacLandau
end

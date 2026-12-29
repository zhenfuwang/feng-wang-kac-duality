import KacLandau.WeakForm

/-! # Collision geometry of a radial weight -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace KacLandau

def gram (v w : Velocity) := kinetic v * kinetic w - ⟪v,w⟫ ^ 2

variable (v w : Velocity)

theorem dot_vel : dot v.ofLp w.ofLp = ⟪v,w⟫ := by
  simp only [dot,PiLp.inner_apply,Real.inner_apply]

theorem gram_symm : gram v w = gram w v := by
  rw [gram,gram,mul_comm,real_inner_comm]

theorem gram_nn : 0 ≤ gram v w := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
  rw [sq_abs,mul_pow] at h
  exact sub_nonneg.mpr h

theorem gram_sub : gram (v-w) v = gram v w := by
  unfold gram kinetic
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm v w]
  ring

theorem gram_le : gram v w ≤ size v * size w :=
  (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_left zero_le_one) (kinetic_nn w) (size_pos v).le)

theorem gram_relative : gram v w ≤ ‖v-w‖^2 * size v := by
  rw [← gram_sub v w]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (kinetic_nn _))

theorem transverse_trace :
    ∑ i, ∑ j, transverse v i j * delta j i = 2 * kinetic v := by
  simp only [delta,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,transverse,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,kinetic,
    EuclideanSpace.real_norm_sq_eq,← sq]
  push_cast
  ring

theorem transverse_form : form (transverse v) w.ofLp w.ofLp = gram v w := by
  have e : ∑ i, ∑ j, v i * v j * (w i * w j) = ⟪v,w⟫^2 := by
    rw [← dot_vel,sq,dot,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [form,contract,outer,transverse,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq,mem_univ,↓reduceIte,e]
  rw [← mul_sum,gram]
  simp only [kinetic,EuclideanSpace.real_norm_sq_eq,← sq]

theorem diffusion_form (γ : ℝ) :
    form (diffusion γ v) w.ofLp w.ofLp = ‖v‖ ^ γ * gram v w := by
  rw [← transverse_form v w]
  simp only [form,contract,diffusion,mul_assoc,mul_sum]

theorem kinetic_delta :
    kinetic (v-w) - 2 * ⟪v-w,v⟫ = size w - size v := by
  unfold size kinetic
  rw [inner_sub_left,norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_comm v w]
  ring

namespace MomentCut
variable (c : MomentCut) (γ : ℝ)

theorem drift_weight :
    dot (drift γ (v-w)) (grad c.W v) = -4 * ‖v-w‖^γ * (c.F v * ⟪v-w,v⟫) := by
  rw [← dot_vel]
  simp only [dot,drift,← dx_grad,c.dx_W,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem diffusion_weight :
    contract (diffusion γ (v-w)) (second c.W v) =
      4 * ‖v-w‖^γ * (kinetic (v-w) * c.F v + gram v w * c.G v) := by
  have e (i j : Axis) : diffusion γ (v-w) i j * second c.W v i j =
      (2 * ‖v-w‖^γ * c.F v) * (transverse (v-w) i j * delta j i) +
      (4 * ‖v-w‖^γ * c.G v) * (transverse (v-w) i j * (v i * v j)) := by
    rw [second,c.dx_dx_W,diffusion]
    ring
  have h : (∑ i, ∑ j, transverse (v-w) i j * (v i * v j)) = gram v w :=
    (transverse_form (v-w) v).trans (gram_sub _ _)
  simp only [contract,e,sum_add_distrib,← mul_sum,transverse_trace,h]
  ring

theorem weak_eq :
    weakPair γ c.W (v,w) =
      4 * ‖v-w‖^γ * ((size w - size v) * c.F v + gram v w * c.G v) := by
  simp only [weakPair,pairOp,c.diffusion_weight,c.drift_weight,← kinetic_delta v w]
  ring

theorem sym_eq :
    symPair γ c.W (v,w) = 4 * ‖v-w‖^γ *
      ((size w - size v) * (c.F v - c.F w) + gram v w * (c.G v + c.G w)) := by
  simp only [symPair,Prod.swap_prod_mk,c.weak_eq,norm_sub_rev w v,gram_symm w v]
  ring

theorem sym_swap : symPair γ c.W (v,w) = symPair γ c.W (w,v) := add_comm _ _

theorem far_balance (e : size w ≤ size v) :
    (size w - size v) * (c.F v - c.F w) + gram v w * (c.G v + c.G w) ≤
      12 * c.F v * size w := by
  have p := size_pos v
  have q := size_pos w
  have m : c.F w ≤ c.F v := c.slope_mono q e
  have n : c.G w * size w * (size v-size w) / size v ≤ c.F v - c.F w := c.gap q e
  have t : c.G w * size w * (size v - 2*size w) ≤ (c.F v - c.F w) * (size v - size w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right n (sub_nonneg.mpr e))
    rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (size w)]) q.le) (c.G_pos w).le
  have u : size v * c.G v ≤ 4 * c.F v := c.bend_le p
  have a : size w * c.G w ≤ 4 * c.F v := (c.bend_le q).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  have b := mul_le_mul_of_nonneg_right (gram_le v w) (add_pos (c.G_pos v) (c.G_pos w)).le
  linarith only [t,b,mul_le_mul_of_nonneg_right u q.le,mul_le_mul_of_nonneg_right a q.le]

theorem near_balance (e : size w ≤ size v) :
    (size w - size v) * (c.F v - c.F w) + gram v w * (c.G v + c.G w) ≤
      8 * c.F v * ‖v-w‖ ^ 2 := by
  have m : c.F w ≤ c.F v := c.slope_mono (size_pos _) e
  have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr m)
  have b := mul_le_mul_of_nonneg_right (gram_relative v w) (c.G_pos v).le
  have d := mul_le_mul_of_nonneg_right (gram_relative w v) (c.G_pos w).le
  rw [norm_sub_rev w v,gram_symm w v] at d
  have u : size v * c.G v ≤ 4 * c.F v := c.bend_le (size_pos _)
  have t : size w * c.G w ≤ 4 * c.F v := (c.bend_le (size_pos _)).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  linarith only [a,b,d,mul_le_mul_of_nonneg_right u (sq_nonneg ‖v-w‖),
    mul_le_mul_of_nonneg_right t (sq_nonneg ‖v-w‖)]

def major (v w : Velocity) := c.W v * (size w + singular (v-w))

theorem major_nn : 0 ≤ c.major v w :=
  mul_nonneg (c.W_pos _).le (add_nonneg (size_pos _).le (singular_nn _))

theorem major_size : c.W v * size w ≤ c.major v w :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (singular_nn _)) (c.W_pos _).le

theorem major_local : c.W v * (1 + singular (v-w)) ≤ c.major v w :=
  mul_le_mul_of_nonneg_left (add_le_add (size_ge _) le_rfl) (c.W_pos _).le

theorem sym_le_order (l : -3 ≤ γ) (r : γ ≤ 1) (e : size w ≤ size v) :
    symPair γ c.W (v,w) ≤ 480 * c.major v w := by
  have a := Real.rpow_nonneg (norm_nonneg (v-w)) γ
  have b := c.F_pos v
  have := c.W_pos v
  have d := size_pos w
  have g : size v * c.F v ≤ 5 * c.W v := (c.value_bounds (size_ge v)).2
  rw [c.sym_eq]
  rcases lt_or_ge ‖v-w‖ 1 with h|h
  · have k : ‖v-w‖^γ * ‖v-w‖^2 ≤ 1 + singular (v-w) := by
      by_cases u : ‖v-w‖ = 0
      · rw [u,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
        exact add_nonneg zero_le_one (singular_nn _)
      rw [← Real.rpow_add_natCast u]
      exact power_near (by push_cast; linarith) h
    have j : c.F v ≤ 5 * c.W v := (le_mul_of_one_le_left b.le (size_ge _)).trans g
    calc
      _ ≤ 4 * ‖v-w‖ ^ γ * (8 * c.F v * ‖v-w‖^2) :=
        mul_le_mul_of_nonneg_left (c.near_balance v w e) (by positivity)
      _ = 32 * c.F v * (‖v-w‖^γ * ‖v-w‖^2) := by ring
      _ ≤ 32 * (5*c.W v) * (1 + singular (v-w)) := by gcongr
      _ = 160 * (c.W v * (1 + singular (v-w))) := by ring
      _ ≤ 480 * c.major v w := by
        linarith only [c.major_nn v w,c.major_local v w]
  · have k : ‖v-w‖^γ ≤ 2 * size v := by
      refine (Real.rpow_le_rpow_of_exponent_le h r).trans ?_
      rw [Real.rpow_one,two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_le_size _) ((norm_le_size _).trans e))
    calc
      _ ≤ 4 * ‖v-w‖ ^ γ * (12 * c.F v * size w) :=
        mul_le_mul_of_nonneg_left (c.far_balance v w e) (by positivity)
      _ ≤ 4 * (2 * size v) * (12 * c.F v * size w) := by gcongr
      _ = 96 * (size v * c.F v) * size w := by ring
      _ ≤ 96 * (5 * c.W v) * size w := by gcongr
      _ = 480 * (c.W v * size w) := by ring
      _ ≤ 480 * c.major v w := mul_le_mul_of_nonneg_left (c.major_size _ _) (by norm_num)

theorem sym_le (l : -3 ≤ γ) (r : γ ≤ 1) :
    symPair γ c.W (v,w) ≤ 480 * (c.major v w + c.major w v) := by
  rcases le_total (size w) (size v) with e|e
  · exact (c.sym_le_order v w γ l r e).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (c.major_nn _ _)) (by norm_num))
  rw [c.sym_swap]
  exact (c.sym_le_order w v γ l r e).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (c.major_nn _ _)) (by norm_num))

end MomentCut
end KacLandau
end

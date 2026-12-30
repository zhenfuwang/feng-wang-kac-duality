import KacLandau.HardAngularBasic

/-! # The degree-two angular mode of the two-particle generator

For two particles both ordered collisions rotate the same relative velocity.
Summing the second variations over ordered pairs of axes gives twice the
spherical Laplacian. A trace-free quadratic therefore contributes a factor
of minus twelve.
-/

noncomputable section
open Finset
open scoped ContDiff
namespace KacLandau.Hard

theorem z_hit {i j : Fin 2} (h : i ≠ j) (a b : Axis) (t : ℝ) (x : Config 2) :
    z (hit (i,j,a,b) t x) = turn a b t (z x) := by
  have cases : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact relative 0 1 a b t x
  change collide 1 0 a b t x 0 - collide 1 0 a b t x 1 = turn a b t (x 0 - x 1)
  rw [← neg_sub,relative,← neg_sub (x 1) (x 0),← neg_one_smul ℝ (x 1 - x 0),
    turn_smul,neg_one_smul]

private theorem eval (φ : Config 2 → ℝ) (d : ContDiff ℝ ∞ φ) (x : Config 2)
    (c : ℝ) (e : ∀ i j : Fin 2, i ≠ j →
      ∑ a : Axis, ∑ b : Axis, angular (i,j,a,b) φ x = c) :
    L0 φ x = Appendix.cutoffProfile ‖z x‖ * (‖z x‖ ^ (-3 : ℝ) * c) := by
  let rate (i j : Fin 2) := Appendix.cutoffProfile ‖x i - x j‖ * (‖x i - x j‖ ^ (-3 : ℝ))
  have eq : L0 φ x = ∑ i : Fin 2, ∑ j : Fin 2,
      rate i j * (∑ a : Axis, ∑ b : Axis, angular (i,j,a,b) φ x) / 2 := by
    rw [L0,Barrier.regularized_angular _ _ _ (d.of_le (by norm_cast)),one_mul,add_sub_cancel_right]
    simp only [Fintype.sum_prod_type,rel,div_one,Nat.cast_ofNat,rate,mul_sum,sum_div,mul_assoc]
  have diag (i) : rate i i = 0 := by
    simp only [rate,sub_self,norm_zero,Appendix.profile_zero 0 zero_le_one,zero_mul]
  have flip : rate 1 0 = rate 0 1 := by simp only [rate,norm_sub_rev (x 1) (x 0)]
  rw [eq]
  simp only [Fin.sum_univ_two,diag,zero_mul,zero_div,zero_add,add_zero,flip,
    e 0 1 (by decide),e 1 0 (by decide)]
  unfold rate z
  ring

variable {κ B : ℝ → ℝ}

theorem L0_radial (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B) (x : Config 2) :
    L0 (radial κ B) x = 0 := by
  rw [eval _ (radial_smooth d b) x 0,mul_zero,mul_zero]
  intro i j h
  have eq (p q : Axis) :
      orbit (i,j,p,q) (radial κ B) x = fun _ => radial κ B x := by
    funext t
    simp only [orbit,radial,scale_hit_energy,s,z_hit h,norm_turn]
  simp only [angular,eq,deriv_const',sum_const_zero]

private def variation (a b : Axis) (v : Velocity) (c : Axis) : ℝ :=
  2 * ((spin a b v c)^2 + v c * spin a b (spin a b v) c)

private theorem second (a b : Axis) (v : Velocity) :
    deriv (deriv (fun t => (turn a b t v 0)^2 - (turn a b t v 1)^2)) 0 =
      variation a b v 0 - variation a b v 1 := by
  have first (c : Axis) (t : ℝ) :
      HasDerivAt (fun r => turn a b r v c) (spin a b (turn a b t v) c) t :=
    (EuclideanSpace.proj c : Velocity →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (turn_deriv a b v t)
  have next (c : Axis) :
      HasDerivAt (fun r => spin a b (turn a b r v) c) (spin a b (spin a b (turn a b 0 v)) c) 0 :=
    (EuclideanSpace.proj c : Velocity →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((spinCLM a b).hasFDerivAt.comp_hasDerivAt 0 (turn_deriv a b v 0))
  have e : deriv (fun t => (turn a b t v 0)^2 - (turn a b t v 1)^2) =
      fun t => 2 * (turn a b t v 0 * spin a b (turn a b t v) 0) -
        2 * (turn a b t v 1 * spin a b (turn a b t v) 1) := by
    funext t
    refine ((first 0 t |>.pow 2).sub (first 1 t |>.pow 2)).deriv.trans ?_
    norm_num
    ring
  rw [e]
  refine (((first 0 0).mul (next 0) |>.const_mul 2).sub
    ((first 1 0).mul (next 1) |>.const_mul 2)).deriv.trans ?_
  simp only [variation,turn_zero]
  ring

private theorem variation_sum (v : Velocity) :
    ∑ a : Axis, ∑ b : Axis, (variation a b v 0 - variation a b v 1) =
      -12 * ((v 0)^2 - (v 1)^2) := by
  simp [Axis,Fin.sum_univ_three,variation,spin_apply]
  ring

theorem L0_quad (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B) (x : Config 2) :
    L0 (quad κ B) x = Appendix.cutoffProfile ‖z x‖ *
      (‖z x‖ ^ (-3 : ℝ) * (-12 * quad κ B x)) := by
  apply eval _ (quad_smooth d b)
  intro i j h
  have e (p q : Axis) : angular (i,j,p,q) (quad κ B) x =
      radial κ B x * (variation p q (z x) 0 - variation p q (z x) 1) := by
    have eq : orbit (i,j,p,q) (quad κ B) x =
        fun t => radial κ B x * ((turn p q t (z x) 0)^2 - (turn p q t (z x) 1)^2) := by
      funext t
      simp only [orbit,quad,radial,scale_hit_energy,s,A,z_hit h,norm_turn]
    rw [angular,eq]
    have dc (c : ℝ) (f : ℝ → ℝ) :
        deriv (fun t => c * f t) = fun t => c * deriv f t := by
      funext t
      rw [deriv_const_mul_field]
    rw [dc,deriv_const_mul_field,second]
  simp only [e,← mul_sum,variation_sum,radial,quad,A]
  ring

end KacLandau.Hard
end

import KacLandau.JointFisherAxis

/-! # Spatial derivatives of the unregularized pair frequency -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (i j : Fin n)

open scoped RealInnerProductSpace

def power (γ : ℝ) (x : Config n) := ‖z i j x‖^γ

theorem power_eq (γ : ℝ) : power i j γ = fun y => (‖L i j y‖^2)^(γ/2) := by
  funext y
  rw [L_apply,← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [power,mul_div_cancel₀,mul_comm]

theorem power_diff (γ : ℝ) {x : Config n} (e : z i j x ≠ 0) :
    DifferentiableAt ℝ (power i j γ) x := by
  rw [power_eq]
  have h : ‖L i j x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr e)
  exact (((L i j).hasFDerivAt.norm_sq).rpow_const (Or.inl h)).differentiableAt

theorem power_derivative (γ : ℝ) {x : Config n} (e : z i j x ≠ 0) (k : Fin n) (c : Axis) :
    dir (unit (k,c)) (power i j γ) x =
    power i j γ x * (γ * dz i j k * z i j x c / ‖z i j x‖^2) := by
  have h : ‖L i j x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr e)
  rw [power_eq,dir,(((L i j).hasFDerivAt.norm_sq).rpow_const
    (p := γ/2) (Or.inl h)).fderiv,Real.rpow_sub_one h]
  simp [L_unit]
  simp only [L_apply]
  ring

theorem three (lo : -2 ≤ γ) (hi : γ ≤ 2) (d : ContDiff ℝ 2 f)
    {x : Config n} (e : z i j x ≠ 0) (k : Fin n) :
    0 ≤ ∑ c : Axis, ∑ a : Axis, dir (unit (k,c)) (v i j f a) x *
      dir (unit (k,c)) (fun y => power i j γ y * v i j f a y) x := by
  have h := completion (z i j x) (fun a => v i j f a x)
    (fun c a => dir (unit (k,c)) (v i j f a) x) (dz i j k) e lo hi
    (orthogonal i j f x) (constraint i j d x k)
  refine (mul_nonneg (show 0 ≤ power i j γ x by unfold power; positivity) h).trans_eq ?_
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  have b : DifferentiableAt ℝ (v i j f a) x :=
    (Barrier.Entropy.Root.Uniqueness.tangent_diff _ d).differentiable (by decide) x
  have r := power_derivative i j γ e k c
  unfold dir at r ⊢
  rw [fderiv_fun_mul (power_diff i j γ e) b]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,r]
  ring

end JointFisher.Angular

end KacLandau
end

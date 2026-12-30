import KacLandau.JointFullLocalRate

/-! # Localized angular first variation for a general smooth frequency -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier


open MaxwellMolecules

theorem variation_cont (d : ContDiff ℝ 1 f) (e : ContDiff ℝ 1 g) :
    Continuous (variation f g) := by
  have a := d.continuous_fderiv one_ne_zero
  have b := e.continuous_fderiv one_ne_zero
  exact (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (a.clm_apply continuous_const).mul (b.clm_apply continuous_const))).sub
      ((continuous_finsetSum _ fun _ _ => (a.clm_apply continuous_const).mul
        (a.clm_apply continuous_const)).mul e.continuous)

theorem variation_diff (d : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (variation f g) := by
  have a := d.fderiv_right (m := 1) (by norm_num)
  have b := e.fderiv_right (m := 1) (by norm_num)
  exact (contDiff_const.mul (ContDiff.sum fun _ _ =>
    (a.clm_apply contDiff_const).mul (b.clm_apply contDiff_const))).sub
      ((ContDiff.sum fun _ _ => (a.clm_apply contDiff_const).mul
        (a.clm_apply contDiff_const)).mul (one e))

theorem variation_add (f : Config n → ℝ) (d : ContDiff ℝ 1 g)
    (e : ContDiff ℝ 1 w) (x) :
    variation f (fun y => g y + w y) x = variation f g x + variation f w x := by
  simp only [variation,form,dir_add _ _ (d.differentiable one_ne_zero)
    (e.differentiable one_ne_zero),mul_add,sum_add_distrib]; ring

theorem variation_scale (f : Config n → ℝ) (d : ContDiff ℝ 1 g) (a : ℝ) (x) :
    variation f (fun y => a * g y) x = a * variation f g x := by
  have m (u) : dir u (fun y => a * g y) x = a * dir u g x := by
    unfold dir; rw [fderiv_const_mul (d.differentiable one_ne_zero x)]; rfl
  simp only [variation,form,m,mul_left_comm _ a,← mul_sum]
  ring

theorem variation_sums {α : Type} [Fintype α] (f : Config n → ℝ)
    {A : α → Config n → ℝ} (d : ∀ l, ContDiff ℝ 1 (A l)) (x) :
    variation f (fun y => ∑ l, A l y) x = ∑ l, variation f (A l) x := by
  have m (u) : dir u (fun y => ∑ l, A l y) x = ∑ l, dir u (A l) x := by
    unfold dir; rw [fderiv_fun_sum (A := A) (fun l _ => (d l).differentiable one_ne_zero x)]; simp
  simp only [variation,form,m,mul_sum,sum_sub_distrib]
  rw [sum_comm (f := fun i l => 2 * (dir (unit i) f x * dir (unit i) (A l) x))]

theorem score_factor (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (b : ContDiff ℝ 1 g)
    (A : Config n → ℝ) (x) :
    form A (fun y => f y * g y) x - form A (potential f) x * (f x * g x) =
      f x * form A g x := by
  unfold form
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold dir
  rw [fderiv_fun_mul (d.differentiable (by decide) x) (b.differentiable one_ne_zero x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [log_derivative d p]
  ring

end KacLandau.JointFisher.Angular.Full
end

import KacLandau.JointFisherIntegrate

/-! # The angular flux and Fisher loss for a positive smooth density -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (l : Label n) {g : Config n → ℝ} {x : Config n}

open Barrier.Entropy.Root.Uniqueness
theorem tangent_two (d : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (tangent l f) :=
  (d.fderiv_right (m := 2) (by norm_num)).clm_apply (B l).contDiff

theorem weighted_diff (γ : ℝ) (d : ContDiff ℝ 3 f) (h : rel l x ≠ 0) :
    ContDiffAt ℝ 2 (weighted γ l f) x := by
  have b : ContDiff ℝ 2 (rel l) := (L l.1 l.2.1).contDiff
  exact ((b.contDiffAt.norm ℝ h).rpow_const_of_ne (norm_ne_zero_iff.mpr h)).mul
    (tangent_two l d).contDiffAt

theorem tangent_weighted (γ : ℝ) (d : ContDiff ℝ 3 f) (y : Config n) :
    tangent l (weighted γ l f) y = ‖rel l y‖^γ * angular l f y := by
  have r : ContDiff ℝ 2 f := d.of_le (by decide)
  rw [angular_eq _ _ _ r,← twice_tangent l r]
  by_cases h : rel l y = 0
  · simp [tangent,firstV,h]
  refine product l (power_diff _ _ _ h) (fun s w => ?_)
    ((tangent_diff l r).differentiable (by decide) y)
  exact congrArg (fun q : ℝ => q^γ) (norm_rel_hit l w s)

def potential (f : Config n → ℝ) := fun x => Real.log (f x)

theorem log_diff (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) :
    ContDiff ℝ 3 (potential f) := d.log (fun y => (p y).ne')

theorem log_derivative (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) (y u : Config n) :
    fderiv ℝ f y u = f y * fderiv ℝ (potential f) y u := by
  unfold potential
  rw [((d.differentiable (by decide) y).hasFDerivAt.log (p y).ne').fderiv,
    _root_.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (p y).ne']

theorem loss_eq (γ : ℝ) (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) (h : rel l x ≠ 0) :
    form (tangent l (potential f)) (weighted γ l f) x -
      form (tangent l (potential f)) (potential f) x * weighted γ l f x =
        f x * loss γ l (potential f) x := by
  have e : weighted γ l f = fun y => f y * weighted γ l (potential f) y := by
    funext y
    unfold weighted tangent
    rw [log_derivative d p]
    ring
  unfold loss form
  rw [e,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold dir
  rw [fderiv_fun_mul (d.differentiable (by decide) x)
    ((weighted_diff l γ (log_diff d p) h).differentiableAt (by decide))]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [log_derivative d p]
  ring

end JointFisher.Angular

end KacLandau
end

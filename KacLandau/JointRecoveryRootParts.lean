import KacLandau.JointRecoveryStrong
import KacLandau.HierarchyMollProducts

/-! # The square-root gradient identity for positive approximations -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open MaxwellMolecules
open scoped RealInnerProductSpace
variable {R Q : PDF (Config n)} {w : Scores R}


theorem root_parts (h : WeakScore R w) (s : ContDiff ℝ 1 R.val) (p : ∀ x, 0 < R x)
    (i : Index n) (d : ContDiff ℝ 1 φ) (c : HasCompactSupport φ) :
    2 * (∫ x, root R x * fderiv ℝ φ x (unit i)) =
      -(∫ x, weighted R w x i * φ x) := by
  have r : ContDiff ℝ 1 (root R) := s.sqrt (fun x => (p x).ne')
  have a (x) : 0 < root R x := Real.sqrt_pos.mpr (p x)
  let ψ := fun x => φ x / root R x
  have e : ContDiff ℝ 1 ψ := d.div r fun x => (a x).ne'
  have k : HasCompactSupport ψ := by
    refine HasCompactSupport.intro c.isCompact fun x hx => ?_
    simp [ψ,image_eq_zero_of_notMem_tsupport hx]
  have b := h.distribution i e k
  rw [PDF.expect,PDF.expect] at b
  have j : (∫ x, R x * (w x i * ψ x)) = ∫ x, weighted R w x i * φ x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change R x * (w x i * (φ x / root R x)) = root R x * w x i * φ x
    field_simp [(a x).ne']
    rw [show root R x ^ 2 = R x from Real.sq_sqrt (R.nonneg x)]
    ring
  rw [j] at b
  have y (x) : root R x * fderiv ℝ φ x (unit i) =
      R x * fderiv ℝ ψ x (unit i) + fderiv ℝ (root R) x (unit i) * φ x := by
    have l : φ = fun y => root R y * ψ y := funext fun y => (mul_div_cancel₀ _ (a y).ne').symm
    have t := fderiv_fun_mul (r.differentiable (by decide) x) (e.differentiable (by decide) x)
    rw [← l] at t
    rw [t,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    conv_rhs => rw [l]
    have l' : root R x ^ 2 = R x := Real.sq_sqrt (R.nonneg x)
    linear_combination fderiv ℝ ψ x (unit i) * l'
  have t : HasCompactSupport (fun x => fderiv ℝ φ x (unit i)) :=
    (c.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A (unit i)) rfl
  have u : Integrable (fun x => root R x * fderiv ℝ φ x (unit i)) :=
    (r.continuous.mul ((d.continuous_fderiv (by decide)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport t.mul_left
  have q : Integrable (fun x => fderiv ℝ (root R) x (unit i) * φ x) :=
    (((r.continuous_fderiv (by decide)).clm_apply continuous_const).mul d.continuous)
      |>.integrable_of_hasCompactSupport c.mul_left
  have m : Integrable (fun x => root R x * φ x) :=
    (r.continuous.mul d.continuous).integrable_of_hasCompactSupport c.mul_left
  have z := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable q u m
    (fun x _ => r.differentiable (by decide) x) (fun x _ => d.differentiable (by decide) x)
  have l : (∫ x, root R x * fderiv ℝ φ x (unit i)) -
      (∫ x, fderiv ℝ (root R) x (unit i) * φ x) = ∫ x, R x * fderiv ℝ ψ x (unit i) := by
    rw [← integral_sub u q]
    exact integral_congr_ae (ae_of_all _ fun x => sub_eq_of_eq_add (y x))
  linarith only [l,z,b]

end KacLandau.JointFisher.Recovery
end

import KacLandau.JointFisherSkew

/-! # Angular commutation formula for the first variation of Fisher information -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (l : Label n) {g : Config n → ℝ} {x : Config n}

theorem dir_diff (d : ContDiffAt ℝ 2 f x) (u : Config n) :
    DifferentiableAt ℝ (dir u f) x :=
  ((d.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt (by decide)

theorem form_diff (d : ContDiffAt ℝ 2 f x) (e : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (form f g) x :=
  DifferentiableAt.fun_sum (fun _ _ => (dir_diff d _).mul (dir_diff e _))

theorem tangent_form (d : ContDiffAt ℝ 2 f x) (e : ContDiffAt ℝ 2 g x) :
    tangent l (form f g) x = form (tangent l f) g x + form f (tangent l g) x := by
  have h (r : Index n) : tangent l (fun y => dir (unit r) f y * dir (unit r) g y) x =
      dir (unit r) f x * tangent l (dir (unit r) g) x +
      tangent l (dir (unit r) f) x * dir (unit r) g x := by
    unfold tangent
    rw [fderiv_fun_mul (dir_diff d _) (dir_diff e _)]
    simp [mul_comm]
  have u : tangent l (form f g) x =
      ∑ r : Index n, tangent l (fun y => dir (unit r) f y * dir (unit r) g y) x := by
    unfold tangent form
    rw [fderiv_fun_sum (A := fun r y => dir (unit r) f y * dir (unit r) g y)
      (fun _ _ => (dir_diff d _).mul (dir_diff e _))]
    simp
  rw [u]
  simp only [h,form,commute l d,commute l e,add_mul,mul_add,sum_add_distrib]
  have a := skew_sum l (fderiv ℝ f x) (fderiv ℝ g x)
  unfold dir
  linarith

def variation (f g : Config n → ℝ) (x : Config n) :=
  2 * form f g x - form f f x * g x

theorem tangent_variation (d : ContDiffAt ℝ 2 f x) (e : ContDiffAt ℝ 2 g x) :
    tangent l (variation f g) x = variation f (tangent l g) x +
      2 * (form (tangent l f) g x - form (tangent l f) f x * g x) := by
  have b : form f (tangent l f) x = form (tangent l f) f x := by
    simp [form,mul_comm]
  have a := form_diff d e
  have r := form_diff d d
  have c := e.differentiableAt (by decide)
  have z : tangent l (variation f g) x = 2 * tangent l (form f g) x -
      (form f f x * tangent l g x + tangent l (form f f) x * g x) := by
    unfold tangent variation
    rw [fderiv_fun_sub (a.const_mul _) (r.fun_mul c),fderiv_const_mul a,fderiv_fun_mul r c]
    simp [mul_comm]
  rw [z,tangent_form l d e,tangent_form l d d,b,variation]
  ring

end JointFisher.Angular

end KacLandau
end

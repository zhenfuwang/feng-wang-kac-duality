import KacLandau.JointFullLoss

/-! # Cartesian derivative of the first variation -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {x : Config n}

theorem dir_form (u : Config n) (d : ContDiffAt ℝ 2 f x) (e : ContDiffAt ℝ 2 g x) :
    dir u (form f g) x = form (dir u f) g x + form f (dir u g) x := by
  have h (r : Index n) : dir u (fun y => dir (unit r) f y * dir (unit r) g y) x =
      dir (unit r) f x * dir u (dir (unit r) g) x +
      dir u (dir (unit r) f) x * dir (unit r) g x := by
    change fderiv ℝ (fun y => dir (unit r) f y * dir (unit r) g y) x u = _
    rw [fderiv_fun_mul (dir_diff d _) (dir_diff e _)]
    simp [mul_comm,dir]
  have T : dir u (form f g) x =
      ∑ r : Index n, dir u (fun y => dir (unit r) f y * dir (unit r) g y) x := by
    unfold dir form
    rw [fderiv_fun_sum (A := fun r y => dir (unit r) f y * dir (unit r) g y)
      (fun _ _ => (dir_diff d _).mul (dir_diff e _))]
    simp [dir]
  rw [T]
  have sw (A : Config n → ℝ) (a : ContDiffAt ℝ 2 A x) (r) :
      dir u (dir (unit r) A) x = dir (unit r) (dir u A) x := by
    unfold dir
    have j := (a.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
    rw [(j.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv,
      (j.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp [a.isSymmSndFDerivAt (by simp) u]
  simp only [h,form,sw _ d,sw _ e,sum_add_distrib,add_comm]

def variation (f g : Config n → ℝ) (x : Config n) :=
  2 * form f g x - form f f x * g x

theorem dir_variation (u : Config n) (d : ContDiffAt ℝ 2 f x) (e : ContDiffAt ℝ 2 g x) :
    dir u (variation f g) x = variation f (dir u g) x +
      2 * (form (dir u f) g x - form (dir u f) f x * g x) := by
  have b : form f (dir u f) x = form (dir u f) f x := by
    simp [form,mul_comm]
  have a := form_diff d e
  have r := form_diff d d
  have c := e.differentiableAt (by decide)
  have z : dir u (variation f g) x = 2 * dir u (form f g) x -
      (form f f x * dir u g x + dir u (form f f) x * g x) := by
    unfold dir variation
    rw [fderiv_fun_sub (a.const_mul _) (r.fun_mul c),fderiv_const_mul a,fderiv_fun_mul r c]
    simp [mul_comm]
  rw [z,dir_form u d e,dir_form u d d,b,variation]
  ring



end KacLandau.JointFisher.Angular.Full
end

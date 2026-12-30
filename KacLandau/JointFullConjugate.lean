import KacLandau.JointFullTurn

/-! # Conjugation of angular derivatives by a half turn -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def sigma (c a : Axis) : ℝ := if c = a then 1 else -1

def sign (c a b : Axis) := sigma c a * sigma c b

theorem sign_mem (c a b : Axis) : sign c a b = 1 ∨ sign c a b = -1 := by
  unfold sign sigma
  split_ifs <;> norm_num

theorem R_basis (r : i ≠ j) (c a : Axis) :
    R i j c (kick i j (basis a)) = sigma c a • kick i j (basis a) := by
  rw [R_apply,z_kick r,← map_smul,← map_add]
  congr 1
  by_cases u : c = a
  · subst c
    simp [sigma,PiLp.smul_apply]; module
  simp [sigma,u,PiLp.smul_apply]
  module

theorem zR_apply (r : i ≠ j) (c a : Axis) (x : Config n) :
    z i j (R i j c x) a = sigma c a * z i j x a := by
  rw [zR r]
  by_cases u : c = a
  · subst c; simp [sigma]; ring
  simp [sigma,u,Ne.symm u]

theorem R_first (r : i ≠ j) (a b c : Axis) (x : Config n) :
    R i j c (firstV (i,j,a,b) x) = sign c a b • firstV (i,j,a,b) (R i j c x) := by
  change R i j c (kick i j ((1/2:ℝ) • spin a b (z i j x))) =
    sign c a b • kick i j ((1/2:ℝ) • spin a b (z i j (R i j c x)))
  simp only [spin,map_smul,map_sub,zR_apply r,R_basis r,sign,sigma]
  split_ifs <;> module

theorem X_R (r : i ≠ j) (a b c : Axis) (d : ContDiff ℝ 1 f) (x : Config n) :
    X i j a b (f ∘ R i j c) x = sign c a b * X i j a b f (R i j c x) := by
  unfold X tangent
  rw [((d.differentiable one_ne_zero _).hasFDerivAt.comp x (R i j c).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,R_first r,map_smul,smul_eq_mul]

def project (i j : Fin n) (a : Axis) (u : ℝ) (f : Config n → ℝ) :=
  fun x => (f x + u * f (R i j a x)) / 2

theorem project_diff {k : WithTop ℕ∞} (i j : Fin n) (a : Axis) (u : ℝ) (d : ContDiff ℝ k f) :
    ContDiff ℝ k (project i j a u f) :=
  (d.add (contDiff_const.mul (d.comp (R i j a).contDiff))).div_const _

theorem X_project (r : i ≠ j) (a b c : Axis) (u : ℝ) (d : ContDiff ℝ 1 f) :
    X i j a b (project i j c u f) =
    project i j c (u * sign c a b) (X i j a b f) := by
  funext x
  let G := f ∘ R i j c
  have k : DifferentiableAt ℝ G x :=
    (d.comp (R i j c).contDiff).differentiable one_ne_zero _
  change X i j a b (fun y => (f y + u * G y) / 2) x = _
  have m := X_R r a b c d x
  unfold X tangent at *
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const ((d.differentiable one_ne_zero x).fun_add (k.const_mul u)),
    fderiv_fun_add (d.differentiable one_ne_zero x) (k.const_mul _),
    fderiv_const_mul k]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,project,G,m]
  ring

end KacLandau.JointFisher.Angular.Full
end

import KacLandau.Kernel
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Spatial derivatives in fixed directions -/

noncomputable section
open scoped ContDiff
namespace KacLandau

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dir (u : E) (f : E → ℝ) (x : E) := fderiv ℝ f x u
def dd (u v : E) (f : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ f) x u v

variable {f g : E → ℝ} (u v x : E)

theorem dir_d (h : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dir u f) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem dir_dir (h : ContDiff ℝ 2 f) : dir u (dir v f) x = dd u v f x := by
  have k := ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x).hasFDerivAt
  unfold dir dd
  rw [(k.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

theorem dir_mul (h : Differentiable ℝ f) (k : Differentiable ℝ g) :
    dir u (fun y => f y * g y) x = f x * dir u g x + g x * dir u f x := by
  unfold dir
  rw [fderiv_fun_mul (h x) (k x)]
  simp

theorem dir_add (h : Differentiable ℝ f) (k : Differentiable ℝ g) :
    dir u (fun y => f y + g y) x = dir u f x + dir u g x := by
  unfold dir
  rw [fderiv_fun_add (h x) (k x)]
  simp

theorem dd_mul (h : ContDiff ℝ 2 f) (k : ContDiff ℝ 2 g) :
    dd u v (fun y => f y * g y) x =
      f x * dd u v g x + dir v g x * dir u f x +
      (g x * dd u v f x + dir v f x * dir u g x) := by
  have a := h.differentiable (by decide)
  have b := k.differentiable (by decide)
  have c := (dir_d v h).differentiable (by decide)
  have d := (dir_d v k).differentiable (by decide)
  rw [← dir_dir u v x (h.mul k),show dir v (fun y => f y * g y) =
    (fun y => f y * dir v g y + g y * dir v f y) from funext fun y => dir_mul v y a b]
  erw [dir_add _ _ (a.mul d) (b.mul c),dir_mul _ _ a d,dir_mul _ _ b c,
    dir_dir _ _ _ k,dir_dir _ _ _ h]

theorem dir_comp {p : E → F} (L : E →L[ℝ] F) (e : ∀ y, HasFDerivAt p L y)
    {a : F → ℝ} (h : Differentiable ℝ a) :
    dir u (fun y => a (p y)) x = dir (L u) a (p x) := by
  change fderiv ℝ (a ∘ p) x u = _
  rw [((h _).hasFDerivAt.comp x (e x)).fderiv]
  rfl

theorem dd_comp {p : E → F} (L : E →L[ℝ] F) (e : ∀ y, HasFDerivAt p L y)
    (k : ContDiff ℝ 2 p) {a : F → ℝ} (h : ContDiff ℝ 2 a) :
    dd u v (fun y => a (p y)) x = dd (L u) (L v) a (p x) := by
  change dd u v (a ∘ p) x = _
  rw [← dir_dir u v x (h.comp k),← dir_dir (L u) (L v) _ h]
  have z : dir v (a ∘ p) = fun y => dir (L v) a (p y) :=
    funext fun y => dir_comp v y L e (h.differentiable (by decide))
  rw [z]
  exact dir_comp u x L e ((dir_d _ h).differentiable (by decide))

def grad (f : Velocity → ℝ) (x : Velocity) : Vec := fun i => dir (basis i) f x
def hess (f : Velocity → ℝ) (x : Velocity) : Mat := fun i j => dd (basis i) (basis j) f x

end KacLandau
end

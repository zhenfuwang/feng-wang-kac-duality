import KacLandau.Convolution
import KacLandau.Regular
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Partial derivatives and integration by parts on velocity space -/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace KacLandau

abbrev dx (i : Axis) (f : Velocity → ℝ) := dir (basis i) f

variable {f g : Velocity → ℝ} (i j : Axis) (v : Velocity)

theorem dx_grad : dx i f v = grad f v i := rfl

theorem dx_dx (h : ContDiff ℝ 2 f) : dx i (dx j f) v = hess f v i j :=
  dir_dir _ _ _ h

theorem dx_const (c : ℝ) : dx i (fun _ => c) v = 0 := by simp [dx,dir]

theorem dx_axis : dx i (fun x => x j) v = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : Velocity →L[ℝ] ℝ) v (basis i) = _
  rw [ContinuousLinearMap.fderiv]
  exact basis_apply _ _

theorem dx_kinetic : dx i kinetic v = 2 * v i := by
  unfold dx dir kinetic
  erw [((hasFDerivAt_id (𝕜 := ℝ) v).norm_sq).fderiv]
  simp [basis,EuclideanSpace.inner_single_right,two_smul,two_mul]

theorem dx_size : dx i size v = 2 * v i := by
  have h := dir_add (basis i) v (differentiable_const (1:ℝ))
    (show Differentiable ℝ kinetic from differentiable_id.norm_sq ℝ)
  exact h.trans (by rw [show dir (basis i) _ v = 0 from dx_const i v 1,zero_add]; exact dx_kinetic i v)

theorem dx_add (d : Differentiable ℝ f) (e : Differentiable ℝ g) :
    dx i (fun x => f x + g x) v = dx i f v + dx i g v := dir_add _ _ d e

theorem dx_sub (d : Differentiable ℝ f) (e : Differentiable ℝ g) :
    dx i (fun x => f x - g x) v = dx i f v - dx i g v := by
  unfold dx dir
  rw [fderiv_fun_sub (d v) (e v)]
  rfl

theorem dx_mul (d : Differentiable ℝ f) (e : Differentiable ℝ g) :
    dx i (fun x => f x * g x) v = f v * dx i g v + g v * dx i f v := dir_mul _ _ d e

theorem dx_const_mul (c : ℝ) (d : Differentiable ℝ f) :
    dx i (fun x => c * f x) v = c * dx i f v := by
  rw [dx_mul _ _ (differentiable_const _) d,dx_const,mul_zero,add_zero]

theorem dx_sum {ι : Type*} (s : Finset ι) {h : ι → Velocity → ℝ}
    (d : ∀ j ∈ s, Differentiable ℝ (h j)) :
    dx i (fun x => ∑ j ∈ s, h j x) v = ∑ j ∈ s, dx i (h j) v := by
  unfold dx dir
  rw [fderiv_fun_sum (A := h) (fun j hj => d j hj v),_root_.sum_apply]

theorem dx_rpow {p : ℝ} (d : Differentiable ℝ f) (e : f v ≠ 0) :
    dx i (fun x => f x ^ p) v = p * f v ^ (p-1) * dx i f v := by
  unfold dx dir
  rw [((d v).hasFDerivAt.rpow_const (p := p) (Or.inl e)).fderiv]
  rfl

theorem dx_inv (d : Differentiable ℝ f) (e : f v ≠ 0) :
    dx i (fun x => (f x)⁻¹) v = -dx i f v / (f v)^2 := by
  unfold dx dir
  erw [((hasDerivAt_inv e).comp_hasFDerivAt v (d v).hasFDerivAt).fderiv]
  simp
  ring

theorem dx_div (d : Differentiable ℝ f) (e : Differentiable ℝ g) (p : ∀ x, g x ≠ 0) :
    dx i (fun x => f x / g x) v = dx i f v / g v - f v * dx i g v / g v ^ 2 := by
  simp only [div_eq_mul_inv]
  erw [dx_mul _ _ d (e.inv p),dx_inv _ _ e (p v)]
  simp only [Pi.inv_apply]
  ring

theorem dx_sq (d : Differentiable ℝ f) :
    dx i (fun x => f x ^ 2) v = 2 * f v * dx i f v := by
  simp only [sq]
  rw [dx_mul _ _ d d]
  ring

theorem dx_ibp (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (a : Integrable (fun x => dx i f x * g x))
    (b : Integrable (fun x => f x * dx i g x))
    (c : Integrable (fun x => f x * g x)) :
    (∫ x, f x * dx i g x) = -∫ x, dx i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b c
    (fun x _ => df x) (fun x _ => dg x)

theorem ibp (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (a : Growth f) (b : Growth (dx i f)) (c : Rapid g) (d : Rapid (dx i g)) :
    (∫ x, f x * dx i g x) = -∫ x, dx i f x * g x :=
  dx_ibp i df dg (b.mul_rapid c).integrable (a.mul_rapid d).integrable (a.mul_rapid c).integrable

theorem ibp' (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (a : Rapid f) (b : Rapid (dx i f)) (c : Growth g) (d : Growth (dx i g)) :
    (∫ x, f x * dx i g x) = -∫ x, dx i f x * g x :=
  dx_ibp i df dg (b.mul_growth c).integrable (a.mul_growth d).integrable (a.mul_growth c).integrable

@[fun_prop] theorem kinetic_diff : Differentiable ℝ kinetic := differentiable_id.norm_sq ℝ

@[fun_prop] theorem size_diff : Differentiable ℝ size := by unfold size; fun_prop

@[fun_prop] theorem axis_diff : Differentiable ℝ (fun x : Velocity => x i) :=
  (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ).differentiable

@[fun_prop] theorem axis_growth : Growth (fun x : Velocity => x i) :=
  growth_id.major (axis_diff _).continuous fun x => (Real.norm_eq_abs _).le.trans (axis_bound x i)

theorem Profile.diff (p : Profile f) : Differentiable ℝ f :=
  p.smooth.differentiable (by decide)

theorem Profile.dx_diff (p : Profile f) (j : Axis) : Differentiable ℝ (dx j f) :=
  (dir_d _ p.smooth).differentiable (by decide)

theorem Profile.rap_dx (p : Profile f) (j : Axis) : Rapid (dx j f) := p.grad _

theorem Profile.rap_dxdx (p : Profile f) (i j : Axis) : Rapid (dx i (dx j f)) := by
  rw [show dx i (dx j f) = _ from funext fun x => dx_dx i j x p.smooth]
  exact p.hess i j

theorem Profile.rap_deriv_dx (p : Profile f) (j : Axis) : Rapid (fderiv ℝ (dx j f)) := by
  have e : fderiv ℝ (dx j f) = fun x => (fderiv ℝ (fderiv ℝ f) x).flip (basis j) := by
    funext x
    ext u
    exact dir_dir u _ x p.smooth
  rw [e]
  apply Rapid.apply (v := basis j)
  exact p.rap₂.major ((ContinuousLinearMap.flipₗᵢ ℝ Velocity Velocity ℝ).continuous.comp p.rap₂.cont) (fun x => by simp)

end KacLandau
end

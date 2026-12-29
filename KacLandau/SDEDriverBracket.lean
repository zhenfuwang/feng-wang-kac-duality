import KacLandau.SDEDriverSquare
import KacLandau.SDEIto

/-!
# The bracket density in the independent edge coordinates

The product rule fixes the factor of two. Each channel indexes one
unordered edge and one Euclidean coordinate, precisely as in `stochasticSum`.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE

variable {n : ℕ} {γ : ℝ} {f h : Config n → ℝ}

def bracketDensity (γ : ℝ) (f h : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ c : Channel n, integrand γ f c x * integrand γ h c x

theorem bracketDensity_measurable (γ : ℝ) (d : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 h) :
    Measurable (bracketDensity γ f h) :=
  Finset.measurable_sum _ (fun c _ => (integrand_measurable γ d c).mul
    (integrand_measurable γ e c))

theorem generator_add (γ : ℝ) (d : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 h) (x : Config n) :
    generator γ n (f+h) x = generator γ n f x + generator γ n h x := by
  have k : fderiv ℝ (f+h) = fderiv ℝ f + fderiv ℝ h := by
    funext y
    exact fderiv_add (d.differentiable (by decide) y) (e.differentiable (by decide) y)
  have a := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  have b := (e.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  simp only [generator,k,fderiv_add a b,Pi.add_apply,_root_.add_apply,sum_add_distrib]
  ring

theorem bracketDensity_eq (γ : ℝ) (d : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 h) (x : Config n) :
    bracketDensity γ f h x = generator γ n (f*h) x - (f x * generator γ n h x +
      h x * generator γ n f x) := by
  have k : fderiv ℝ (f*h) = f • fderiv ℝ h + h • fderiv ℝ f := by
    funext y
    rw [fderiv_mul (d.differentiable (by decide) y) (e.differentiable (by decide) y)]
    rfl
  have a := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  have b := (e.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  have p := (((d.differentiable (by decide) x).hasFDerivAt.smul b.hasFDerivAt).add
    ((e.differentiable (by decide) x).hasFDerivAt.smul a.hasFDerivAt)).fderiv
  have u : bracketDensity γ f h x = ∑ r ∈ edges n, ∑ i,
      fderiv ℝ f x (noise γ x r i) * fderiv ℝ h x (noise γ x r i) := by
    rw [bracketDensity,← Finset.sum_coe_sort (edges n),Fintype.sum_prod_type]
    rfl
  rw [u]
  simp only [generator,k,p,Pi.add_apply,(show (f • fderiv ℝ h) x = f x • fderiv ℝ h x from rfl),
    (show (h • fderiv ℝ f) x = h x • fderiv ℝ f x from rfl),_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply,sum_add_distrib,← mul_sum,mul_comm (fderiv ℝ h x _) (fderiv ℝ f x _)]
  ring

theorem bracketDensity_polarize (γ : ℝ) (d : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 h)
    (x : Config n) :
    bracketDensity γ (f+h) (f+h) x = bracketDensity γ f f x + bracketDensity γ h h x +
      2 * bracketDensity γ f h x := by
  simp only [bracketDensity,integrand,
    fderiv_add (d.differentiable (by decide) x) (e.differentiable (by decide) x),
    _root_.add_apply, ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

end KacLandau.SDE
end

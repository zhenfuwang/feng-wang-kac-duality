import KacLandau.HardAngularBasic
import KacLandau.HardRamp
import KacLandau.JointFisherBasic
import KacLandau.ParabolicKernel

/-! # The radial derivative detected by a compact Fisher test -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open JointFisher

theorem ds_dilation (x : Config 2) : fderiv ℝ s x x = 2 * s x := by
  have e : s ∘ (fun t : ℝ => t • x) = fun t => t^2 * s x := by
    funext t
    simp [s,z,← smul_sub,norm_smul,mul_pow]
  have u : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have v := ((s_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 u)
  rw [e,one_smul] at v
  simpa using v.unique (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (s x))

variable {κ : ℝ → ℝ}

def dilation (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ) (a : ℝ) : Field 2 where
  val x := (a * (κ (energy x) * A x)) • x
  smooth := (contDiff_const.mul ((d.comp energy_smooth).mul A_smooth)).smul contDiff_id
    |>.of_le (by simp)
  support := ((energy_compact k).mul_right).mul_left
    |>.smul_right

def localField (h : ℝ) (v : Field 2) : Field 2 where
  val x := strip h (s x) • v.val x
  smooth := (((strip_smooth h).comp s_smooth).of_le (by simp)).smul v.smooth
  support := HasCompactSupport.smul_left (f := fun x => strip h (s x)) v.support

theorem local_div (h : ℝ) (v : Field 2) (x : Config 2) :
    JointFisher.div (localField h v) x = strip h (s x) * JointFisher.div v x +
      deriv (strip h) (s x) * fderiv ℝ s x (v.val x) := by
  have u := (((strip_smooth h).differentiable (by simp) (s x)).hasDerivAt.comp_hasFDerivAt
    x (s_smooth.differentiable (by simp) x).hasFDerivAt)
  simp only [JointFisher.div,localField]
  rw [fderiv_fun_smul (c := fun y => strip h (s y)) u.differentiableAt
    (v.smooth.differentiable (by decide) x)]
  change LinearMap.trace ℝ (Config 2) ((strip h (s x) • (fderiv ℝ v.val x).toLinearMap) +
    (fderiv ℝ (strip h ∘ s) x).toLinearMap.smulRight (v.val x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight,u.fderiv]
  rfl

def remainder (h : ℝ) (v : Field 2) (x : Config 2) :=
  2 * (strip h (s x) * JointFisher.div v x) - strip h (s x)^2 * energy (v.val x)

theorem strip_identity (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (a h : ℝ) (x : Config 2) :
    integrand (localField h (dilation d k a)) x =
      2 * a * (quad κ (innerRamp h) x - quad κ (outerRamp h) x) +
        remainder h (dilation d k a) x := by
  rw [integrand,local_div,remainder]
  simp only [localField,dilation,Barrier.Heat.energy_smul,map_smul,smul_eq_mul,ds_dilation,quad]
  linear_combination 2 * a * κ (energy x) * A x * strip_deriv h (s x)

end KacLandau.Hard
end

import KacLandau.KernelLimit

/-! # The homogeneous Landau equation in divergence form -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

def aBar (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) : Mat :=
  fun i j => convolve (fun z => diffusion γ z i j) f v

def bBar (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) : Vec :=
  fun i => convolve (fun z => drift γ z i) f v

def dA (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (k : Axis) : Mat :=
  fun i j => convolve (fun z => diffusion γ z i j) (dx k f) v

def dB (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (k : Axis) : Vec :=
  fun i => convolve (fun z => drift γ z i) (dx k f) v

/-- The convolution c * f is div (b * f), also for the Coulomb interaction. -/
def cBar (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) := ∑ i, dB γ f v i i

def flux (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) : Vec := fun i =>
  (∑ j, aBar γ f v i j * dx j f v) - bBar γ f v i * f v

/-- div ((a * f) ∇f − (b * f) f), formula (1.2) in the article. -/
def landau (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ i, dx i (fun x => flux γ f x i) v

structure Reference (γ : ℝ) (f : Curve) (a : ScalarField) : Prop extends Regular f a where
  lower : -3 ≤ γ
  upper : γ ≤ 1
  normal : ∀ t, 0 ≤ t → NormalEnergy (f t)
  equation : ∀ t, 0 < t → ∀ v, a t v = landau γ (f t).val v

/-- Spatial hypotheses at a fixed positive time. -/
structure Spatial (γ : ℝ) (f : Velocity → ℝ) : Prop extends Profile f where
  lower : -3 ≤ γ
  upper : γ ≤ 1

theorem Reference.spatial {γ t : ℝ} {f : Curve} {a : ScalarField}
    (h : Reference γ f a) (ht : 0 < t) : Spatial γ (f t).val :=
  ⟨h.profile ht,h.lower,h.upper⟩

theorem aBar_symm (γ : ℝ) (f : Velocity → ℝ) (v) (i j) :
    aBar γ f v i j = aBar γ f v j i := by
  unfold aBar
  rw [show (fun z => diffusion γ z i j) = (fun z => diffusion γ z j i) from
    funext fun _ => diffusion_symm _ _ _ _]

theorem dA_symm (γ : ℝ) (f : Velocity → ℝ) (v) (k i j) :
    dA γ f v k i j = dA γ f v k j i := aBar_symm _ (dx k f) _ _ _

namespace Spatial

variable {γ : ℝ} {f : Velocity → ℝ} (h : Spatial γ f) (v : Velocity) (i j k : Axis)
include h

theorem ma : Mild (fun z => diffusion γ z i j) := diffusion_mild _ _ h.lower h.upper

theorem mb : Mild (fun z => drift γ z i) := drift_mild _ h.lower h.upper

theorem ga : Growth (fun v => aBar γ f v i j) := (h.ma i j).growth h.rap

theorem gb : Growth (fun v => bBar γ f v i) := (h.mb i).growth h.rap

theorem gda : Growth (fun v => dA γ f v k i j) := (h.ma i j).growth (h.rap_dx k)

theorem gdb : Growth (fun v => dB γ f v k i) := (h.mb i).growth (h.rap_dx k)

theorem gc : Growth (cBar γ f) :=
  growth_sum univ (h := fun i v => dB γ f v i i) fun i _ => h.gdb i i

theorem da : Differentiable ℝ (fun v => aBar γ f v i j) :=
  (h.ma i j).diff h.rap h.diff h.rap₁

theorem db : Differentiable ℝ (fun v => bBar γ f v i) :=
  (h.mb i).diff h.rap h.diff h.rap₁

theorem ddb : Differentiable ℝ (fun v => dB γ f v k i) :=
  (h.mb i).diff (h.rap_dx k) (h.dx_diff k) (h.rap_deriv_dx k)

theorem dc : Differentiable ℝ (cBar γ f) := by
  unfold cBar
  exact Differentiable.fun_sum (A := fun i v => dB γ f v i i) fun i _ => h.ddb i i

theorem dx_a : dx k (fun x => aBar γ f x i j) = fun x => dA γ f x k i j :=
  (h.ma i j).dir_eq h.rap h.diff h.rap₁ _

theorem dx_b : dx k (fun x => bBar γ f x i) = fun x => dB γ f x k i :=
  (h.mb i).dir_eq h.rap h.diff h.rap₁ _

theorem dx_c : dx k (cBar γ f) v =
    ∑ i, convolve (fun z => drift γ z i) (dx k (dx i f)) v := by
  unfold cBar
  rw [dx_sum _ _ _ (h := fun i v => dB γ f v i i) (fun i _ => h.ddb i i)]
  exact sum_congr rfl fun i _ => congrFun ((h.mb i).dir_eq
    (h.rap_dx i) (h.dx_diff i) (h.rap_deriv_dx i) (basis k)) v

theorem gdc : Growth (dx k (cBar γ f)) := by
  rw [show dx k (cBar γ f) = _ from funext fun x => h.dx_c x k]
  exact growth_sum univ
    (h := fun i v => convolve (fun z => drift γ z i) (dx k (dx i f)) v)
    fun i _ => (h.mb i).growth (h.rap_dxdx k i)

theorem divA : ∑ j, dA γ f v j i j = bBar γ f v i :=
  diffusion_div v i h.lower h.upper h.rap h.rap_dx h.diff

theorem divA' : ∑ i, dA γ f v i i j = bBar γ f v j := by
  rw [← h.divA v j]
  exact sum_congr rfl fun i _ => dA_symm _ _ _ _ _ _

theorem divB : ∑ i, dx i (fun x => bBar γ f x i) v = cBar γ f v := by
  simp only [h.dx_b,cBar]

theorem traceA : ∑ i, ∑ j, convolve (fun z => diffusion γ z i j)
    (fun w => hess f w i j) v = cBar γ f v := by
  refine sum_congr rfl fun i _ => ?_
  have e (j) : (fun w => hess f w i j) = dx j (dx i f) :=
    funext fun w => (hess_symm h.smooth w i j).trans (dx_dx _ _ _ h.smooth).symm
  simp only [e]
  exact diffusion_div v i h.lower h.upper (h.rap_dx i) (fun j => h.rap_dxdx j i) (h.dx_diff i)

theorem flux_rapid : Rapid (fun v => flux γ f v i) :=
  (rapid_sum univ (h := fun j v => aBar γ f v i j * dx j f v)
    (fun j _ => (h.ga i j).mul_rapid (h.rap_dx j))).sub ((h.gb i).mul_rapid h.rap)

theorem flux_diff : Differentiable ℝ (fun v => flux γ f v i) :=
  (Differentiable.fun_sum (A := fun j v => aBar γ f v i j * dx j f v) (u := univ)
    (fun j _ => (h.da i j).mul (h.dx_diff j))).sub ((h.db i).mul h.diff)

theorem dx_flux :
    dx k (fun x => flux γ f x i) v =
      (∑ j, (aBar γ f v i j * hess f v k j + dx j f v * dA γ f v k i j)) -
        (bBar γ f v i * dx k f v + f v * dB γ f v k i) := by
  have d (j : Axis) : Differentiable ℝ (fun v => aBar γ f v i j * dx j f v) :=
    (h.da i j).mul (h.dx_diff j)
  have e : Differentiable ℝ (fun v => bBar γ f v i * f v) := (h.db i).mul h.diff
  unfold flux
  rw [dx_sub _ _ (Differentiable.fun_sum (A := fun j v => aBar γ f v i j * dx j f v)
    (u := univ) (fun j _ => d j)) e,dx_sum _ _ _ (h := fun j v => aBar γ f v i j * dx j f v)
    (fun j _ => d j),dx_mul _ _ (h.db i) h.diff,h.dx_b]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [dx_mul _ _ (h.da i j) (h.dx_diff j),h.dx_a,dx_dx _ _ _ h.smooth]

theorem flux_rapid_dx : Rapid (dx k (fun v => flux γ f v i)) := by
  rw [show dx k (fun v => flux γ f v i) = _ from funext fun x => h.dx_flux x i k]
  exact (rapid_sum univ (h := fun j v => aBar γ f v i j * hess f v k j +
    dx j f v * dA γ f v k i j) (fun j _ => ((h.ga i j).mul_rapid (h.hess k j)).add
      ((h.rap_dx j).mul_growth (h.gda i j k)))).sub
    (((h.gb i).mul_rapid (h.rap_dx k)).add (h.rap.mul_growth (h.gdb i k)))

theorem nondiv :
    landau γ f v = contract (aBar γ f v) (hess f v) - cBar γ f v * f v := by
  have e : (∑ i, ∑ j, dx j f v * dA γ f v i i j) = ∑ j, bBar γ f v j * dx j f v := by
    rw [sum_comm]
    simp_rw [← mul_sum,h.divA',mul_comm (dx _ f v)]
  simp only [landau,h.dx_flux,sum_sub_distrib,sum_add_distrib,e,← mul_sum,contract,cBar]
  ring

end Spatial
end KacLandau
end

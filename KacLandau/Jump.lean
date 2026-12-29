import KacLandau.Reversible

/-!
# Symmetric jumps on a measure space

The jump rate can be singular before truncation. At each discrete step it is
bounded, and is invariant along both the forward and reverse transformations.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasureSpace X]

@[ext] theorem Test.ext {v w : Test X} (h : ∀ x, v x = w x) : v = w := by
  cases v; cases w; congr; exact funext h

structure Jump (X : Type*) [MeasureSpace X] where
  go : X → X
  back : X → X
  mp : MeasurePreserving go
  invmp : MeasurePreserving back
  left : Function.LeftInverse back go
  right : Function.RightInverse back go
  rate : X → ℝ
  meas : Measurable rate
  bound : ∀ x, rate x ∈ Icc 0 1
  same : ∀ x, rate (go x) = rate x

namespace Jump
variable (e : Jump X)

def reverse : Jump X where
  go := e.back
  back := e.go
  mp := e.invmp
  invmp := e.mp
  left := e.right
  right := e.left
  rate := e.rate
  meas := e.meas
  bound := e.bound
  same x := by simpa only [e.right x] using (e.same (e.back x)).symm

def delta (f : X → ℝ) (x : X) :=
  e.rate x * (f (e.go x) + f (e.back x) - 2 * f x)

theorem rate_mul {f : X → ℝ} (hf : Integrable f) :
    Integrable (fun x => e.rate x * f x) := by
  refine hf.bdd_mul e.meas.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (e.bound x).1]; exact (e.bound x).2

theorem int {f : X → ℝ} (hf : Integrable f) : Integrable (e.delta f) :=
  e.rate_mul (((e.mp.integrable_comp_of_integrable hf).add
    (e.invmp.integrable_comp_of_integrable hf)).sub (hf.const_mul _))

theorem measurable {f : X → ℝ} (hf : Measurable f) : Measurable (e.delta f) :=
  e.meas.mul (((hf.comp e.mp.measurable).add
    (hf.comp e.invmp.measurable)).sub (measurable_const.mul hf))

theorem low (v : Test X) (x : X) : -(2 * e.rate x * v x) ≤ e.delta v.val x := by
  have h := mul_nonneg (e.bound x).1 (add_nonneg (v.nonneg (e.go x)) (v.nonneg (e.back x)))
  unfold delta
  linarith

theorem high (v : Test X) (x : X) : e.delta v.val x ≤ 2 * e.rate x * (1 - v x) := by
  have h := mul_le_mul_of_nonneg_left (add_le_add (v.le_one (e.go x)) (v.le_one (e.back x)))
    (e.bound x).1
  unfold delta
  linarith

theorem half_dual {f : X → ℝ} (hf : Integrable f) (w : Test X) :
    (∫ x, e.rate x * (f (e.go x) * w x)) = ∫ x, e.rate x * (f x * w (e.back x)) := by
  have k := e.rate_mul ((w.comp e.invmp.measurable).mul hf)
  simpa only [Test.comp_apply,e.same,e.left _] using mp_int e.mp k

theorem integral_left {f : X → ℝ} (hf : Integrable f) (w : Test X) :
    (∫ x, e.delta f x * w x) = (∫ x, e.rate x * (f (e.go x) * w x)) +
      (∫ x, e.rate x * (f (e.back x) * w x)) - ∫ x, 2 * (e.rate x * (f x * w x)) := by
  have a := e.rate_mul (w.mul (e.mp.integrable_comp_of_integrable hf))
  have b := e.rate_mul (w.mul (e.invmp.integrable_comp_of_integrable hf))
  have c := (e.rate_mul (w.mul hf)).const_mul (2:ℝ)
  erw [← integral_add a b,← integral_sub (a.add b) c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply,Pi.add_apply,delta]
  ring

theorem integral_right {f : X → ℝ} (hf : Integrable f) (w : Test X) :
    (∫ x, f x * e.delta w.val x) = (∫ x, e.rate x * (f x * w (e.go x))) +
      (∫ x, e.rate x * (f x * w (e.back x))) - ∫ x, 2 * (e.rate x * (f x * w x)) := by
  have a := e.rate_mul ((w.comp e.mp.measurable).mul hf)
  have b := e.rate_mul ((w.comp e.invmp.measurable).mul hf)
  have c := (e.rate_mul (w.mul hf)).const_mul (2:ℝ)
  erw [← integral_add a b,← integral_sub (a.add b) c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Test.comp_apply,Pi.add_apply,delta]
  ring

theorem rev {f : X → ℝ} (hf : Integrable f) (w : Test X) :
    (∫ x, e.delta f x * w x) = ∫ x, f x * e.delta w.val x := by
  rw [e.integral_left hf,e.integral_right hf,e.half_dual hf w,add_comm]
  erw [e.reverse.half_dual hf w]
  rfl

theorem int_right {f : X → ℝ} (hf : Integrable f) (w : Test X) :
    Integrable (fun x => f x * e.delta w.val x) := by
  apply hf.mul_bdd (e.measurable w.meas).aestronglyMeasurable (c := 2)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_le]
  have h := mul_le_mul (e.bound x).2 (w.le_one x) (w.nonneg x) zero_le_one
  have u := mul_nonneg (e.bound x).1 (w.nonneg x)
  constructor <;> linarith [e.low w x,e.high w x,(e.bound x).2]

end Jump
end KacLandau
end

import KacLandau.Landau

/-! # Integrating out a collision partner -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

/-- The collision operator on a product with distinct first and second factors. -/
def mixedPairGrad (g f : Velocity → ℝ) (v w : Velocity) : Vec :=
  fun i => f w * grad g v i - g v * grad f w i

def mixedPairHess (g f : Velocity → ℝ) (v w : Velocity) : Mat :=
  fun i j => f w * hess g v i j + g v * hess f w i j -
    grad g v i * grad f w j - grad f w i * grad g v j

def mixedRaw (γ : ℝ) (g f : Velocity → ℝ) (v w : Velocity) :=
  pairOp γ (v-w) (mixedPairGrad g f v w) (mixedPairHess g f v w)

namespace Spatial

section Mixed

variable {γ : ℝ} {f : Velocity → ℝ} (h : Spatial γ f) (g : Velocity → ℝ) (v : Velocity) (i j : Axis)
include h

theorem mixed_int_A_pair :
    Integrable (fun w => diffusion γ (v-w) i j * mixedPairHess g f v w i j) ∧
    (∫ w, diffusion γ (v-w) i j * mixedPairHess g f v w i j) =
      aBar γ f v i j * hess g v i j +
      g v * convolve (fun z => diffusion γ z i j) (fun w => hess f w i j) v -
      dx i g v * dA γ f v j i j - dx j g v * dA γ f v i i j := by
  let K := fun w => diffusion γ (v-w) i j
  have e : (fun w => diffusion γ (v-w) i j * mixedPairHess g f v w i j) =
      fun w => K w * f w * hess g v i j + g v * (K w * hess f w i j) -
        dx i g v * (K w * dx j f w) - dx j g v * (K w * dx i f w) := by
    funext w
    unfold K mixedPairHess
    simp only [dx_grad]
    ring
  rw [e]
  have p : Integrable (fun w => K w * f w) := (h.ma i j).int' h.rap v
  have q : Integrable (fun w => K w * hess f w i j) := (h.ma i j).int' (h.hess i j) v
  have r (k : Axis) : Integrable (fun w => K w * dx k f w) := (h.ma i j).int' (h.rap_dx k) v
  have u := p.mul_const (hess g v i j)
  have b := q.const_mul (g v)
  have c := (r j).const_mul (dx i g v)
  have d := (r i).const_mul (dx j g v)
  refine ⟨((u.add b).sub c).sub d,?_⟩
  erw [integral_sub ((u.add b).sub c) d,integral_sub (u.add b) c,integral_add u b,
    integral_mul_const,integral_const_mul,integral_const_mul,integral_const_mul]
  simp only [K,aBar,dA,convolve_eq]

theorem mixed_int_B_pair :
    Integrable (fun w => drift γ (v-w) i * mixedPairGrad g f v w i) ∧
    (∫ w, drift γ (v-w) i * mixedPairGrad g f v w i) =
      bBar γ f v i * dx i g v - g v * dB γ f v i i := by
  have e : (fun w => drift γ (v-w) i * mixedPairGrad g f v w i) =
      fun w => drift γ (v-w) i * f w * dx i g v - g v * (drift γ (v-w) i * dx i f w) := by
    funext w
    unfold mixedPairGrad
    simp only [dx_grad]
    ring
  rw [e]
  have p := ((h.mb i).int' h.rap v).mul_const (dx i g v)
  have q := ((h.mb i).int' (h.rap_dx i) v).const_mul (g v)
  refine ⟨p.sub q,?_⟩
  rw [integral_sub p q,integral_mul_const,integral_const_mul]
  simp only [bBar,dB,convolve_eq]

theorem mixed_raw_int : Integrable (mixedRaw γ g f v) := by
  exact (integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
    (fun j _ => (h.mixed_int_A_pair g v i j).1))).add
      ((integrable_finsetSum univ (fun i _ => (h.mixed_int_B_pair g v i).1)).const_mul 2)

theorem mixed_int_A :
    (∫ w, contract (diffusion γ (v-w)) (mixedPairHess g f v w)) =
      contract (aBar γ f v) (hess g v) + g v * cBar γ f v -
      2 * dot (bBar γ f v) (grad g v) := by
  have t : (∑ i, ∑ j, dx j g v * dA γ f v i i j) = dot (bBar γ f v) (grad g v) := by
    rw [sum_comm]
    simp_rw [← mul_sum,h.divA',dx_grad,mul_comm (grad g v _)]
    rfl
  have s : (∑ i, ∑ j, dx i g v * dA γ f v j i j) = dot (bBar γ f v) (grad g v) := by
    simp_rw [← mul_sum,h.divA,dx_grad,mul_comm (grad g v _)]
    rfl
  unfold contract
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ
    fun j _ => (h.mixed_int_A_pair g v i j).1)]
  simp only [integral_finsetSum _ (fun j _ => (h.mixed_int_A_pair g v _ j).1),
    (h.mixed_int_A_pair g v _ _).2,sum_sub_distrib,sum_add_distrib]
  rw [t,s]
  simp only [← mul_sum,h.traceA]
  ring

theorem mixed_int_B :
    (∫ w, dot (drift γ (v-w)) (mixedPairGrad g f v w)) =
      dot (bBar γ f v) (grad g v) - g v * cBar γ f v := by
  unfold dot
  rw [integral_finsetSum _ (fun i _ => (h.mixed_int_B_pair g v i).1)]
  simp only [(h.mixed_int_B_pair g v _).2,sum_sub_distrib,← mul_sum,dx_grad,cBar]

theorem mixed_raw_marginal : ∫ w, mixedRaw γ g f v w = contract (aBar γ f v) (hess g v) - cBar γ f v * g v := by
  unfold mixedRaw pairOp
  have i : Integrable (fun w => contract (diffusion γ (v-w)) (mixedPairHess g f v w)) :=
    integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
      (fun j _ => (h.mixed_int_A_pair g v i j).1))
  have j : Integrable (fun w => dot (drift γ (v-w)) (mixedPairGrad g f v w)) :=
    integrable_finsetSum univ (fun i _ => (h.mixed_int_B_pair g v i).1)
  rw [integral_add i (j.const_mul 2),integral_const_mul,h.mixed_int_A,h.mixed_int_B]
  ring

end Mixed

variable {γ : ℝ} {f : Velocity → ℝ} (h : Spatial γ f) (v : Velocity) (i j : Axis)
include h

theorem int_A_pair :
    Integrable (fun w => diffusion γ (v-w) i j * pairHess f v w i j) ∧
    (∫ w, diffusion γ (v-w) i j * pairHess f v w i j) =
      aBar γ f v i j * hess f v i j +
      f v * convolve (fun z => diffusion γ z i j) (fun w => hess f w i j) v -
      dx i f v * dA γ f v j i j - dx j f v * dA γ f v i i j :=
  h.mixed_int_A_pair f v i j

theorem int_B_pair :
    Integrable (fun w => drift γ (v-w) i * pairGrad f v w i) ∧
    (∫ w, drift γ (v-w) i * pairGrad f v w i) =
      bBar γ f v i * dx i f v - f v * dB γ f v i i :=
  h.mixed_int_B_pair f v i

theorem int_A :
    (∫ w, contract (diffusion γ (v-w)) (pairHess f v w)) =
      contract (aBar γ f v) (hess f v) + f v * cBar γ f v -
      2 * dot (bBar γ f v) (grad f v) :=
  h.mixed_int_A f v

theorem int_B :
    (∫ w, dot (drift γ (v-w)) (pairGrad f v w)) =
      dot (bBar γ f v) (grad f v) - f v * cBar γ f v :=
  h.mixed_int_B f v

theorem raw_int : Integrable (raw γ f v) :=
  h.mixed_raw_int f v

theorem raw_marginal : ∫ w, raw γ f v w = landau γ f v :=
  (h.mixed_raw_marginal f v).trans (h.nondiv v).symm

end Spatial

theorem Reference.marginal {γ t : ℝ} {f : Curve} {a : ScalarField}
    (h : Reference γ f a) (ht : 0 < t) (v) : ∫ w, raw γ (f t).val v w = a t v :=
  ((h.spatial ht).raw_marginal v).trans (h.equation t ht v).symm

end KacLandau
end

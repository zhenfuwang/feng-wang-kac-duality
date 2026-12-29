import KacLandau.Landau

/-! # Integrating out a collision partner -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

namespace Spatial

variable {γ : ℝ} {f : Velocity → ℝ} (h : Spatial γ f) (v : Velocity) (i j : Axis)
include h

theorem int_A_pair :
    Integrable (fun w => diffusion γ (v-w) i j * pairHess f v w i j) ∧
    (∫ w, diffusion γ (v-w) i j * pairHess f v w i j) =
      aBar γ f v i j * hess f v i j +
      f v * convolve (fun z => diffusion γ z i j) (fun w => hess f w i j) v -
      dx i f v * dA γ f v j i j - dx j f v * dA γ f v i i j := by
  let K := fun w => diffusion γ (v-w) i j
  have e : (fun w => diffusion γ (v-w) i j * pairHess f v w i j) =
      fun w => K w * f w * hess f v i j + f v * (K w * hess f w i j) -
        dx i f v * (K w * dx j f w) - dx j f v * (K w * dx i f w) := by
    funext w
    unfold K pairHess
    simp only [dx_grad]
    ring
  rw [e]
  have p : Integrable (fun w => K w * f w) := (h.ma i j).int' h.rap v
  have q : Integrable (fun w => K w * hess f w i j) := (h.ma i j).int' (h.hess i j) v
  have r (k : Axis) : Integrable (fun w => K w * dx k f w) := (h.ma i j).int' (h.rap_dx k) v
  have u := p.mul_const (hess f v i j)
  have b := q.const_mul (f v)
  have c := (r j).const_mul (dx i f v)
  have d := (r i).const_mul (dx j f v)
  refine ⟨((u.add b).sub c).sub d,?_⟩
  erw [integral_sub ((u.add b).sub c) d,integral_sub (u.add b) c,integral_add u b,
    integral_mul_const,integral_const_mul,integral_const_mul,integral_const_mul]
  simp only [K,aBar,dA,convolve_eq]

theorem int_B_pair :
    Integrable (fun w => drift γ (v-w) i * pairGrad f v w i) ∧
    (∫ w, drift γ (v-w) i * pairGrad f v w i) =
      bBar γ f v i * dx i f v - f v * dB γ f v i i := by
  have e : (fun w => drift γ (v-w) i * pairGrad f v w i) =
      fun w => drift γ (v-w) i * f w * dx i f v - f v * (drift γ (v-w) i * dx i f w) := by
    funext w
    unfold pairGrad
    simp only [dx_grad]
    ring
  rw [e]
  have p := ((h.mb i).int' h.rap v).mul_const (dx i f v)
  have q := ((h.mb i).int' (h.rap_dx i) v).const_mul (f v)
  refine ⟨p.sub q,?_⟩
  rw [integral_sub p q,integral_mul_const,integral_const_mul]
  simp only [bBar,dB,convolve_eq]

theorem raw_int : Integrable (raw γ f v) := by
  exact (integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
    (fun j _ => (h.int_A_pair v i j).1))).add
      ((integrable_finsetSum univ (fun i _ => (h.int_B_pair v i).1)).const_mul 2)

theorem int_A :
    (∫ w, contract (diffusion γ (v-w)) (pairHess f v w)) =
      contract (aBar γ f v) (hess f v) + f v * cBar γ f v -
      2 * dot (bBar γ f v) (grad f v) := by
  have t : (∑ i, ∑ j, dx j f v * dA γ f v i i j) = dot (bBar γ f v) (grad f v) := by
    rw [sum_comm]
    simp_rw [← mul_sum,h.divA',dx_grad,mul_comm (grad f v _)]
    rfl
  have s : (∑ i, ∑ j, dx i f v * dA γ f v j i j) = dot (bBar γ f v) (grad f v) := by
    simp_rw [← mul_sum,h.divA,dx_grad,mul_comm (grad f v _)]
    rfl
  unfold contract
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ
    fun j _ => (h.int_A_pair v i j).1)]
  simp only [integral_finsetSum _ (fun j _ => (h.int_A_pair v _ j).1),
    (h.int_A_pair v _ _).2,sum_sub_distrib,sum_add_distrib]
  rw [t,s]
  simp only [← mul_sum,h.traceA]
  ring

theorem int_B :
    (∫ w, dot (drift γ (v-w)) (pairGrad f v w)) =
      dot (bBar γ f v) (grad f v) - f v * cBar γ f v := by
  unfold dot
  rw [integral_finsetSum _ (fun i _ => (h.int_B_pair v i).1)]
  simp only [(h.int_B_pair v _).2,sum_sub_distrib,← mul_sum,dx_grad,cBar]

theorem raw_marginal : ∫ w, raw γ f v w = landau γ f v := by
  unfold raw pairOp
  have i : Integrable (fun w => contract (diffusion γ (v-w)) (pairHess f v w)) :=
    integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
      (fun j _ => (h.int_A_pair v i j).1))
  have j : Integrable (fun w => dot (drift γ (v-w)) (pairGrad f v w)) :=
    integrable_finsetSum univ (fun i _ => (h.int_B_pair v i).1)
  rw [integral_add i (j.const_mul 2),integral_const_mul,h.int_A,h.int_B,h.nondiv]
  ring

end Spatial

theorem Reference.marginal {γ t : ℝ} {f : Curve} {a : ScalarField}
    (h : Reference γ f a) (ht : 0 < t) (v) : ∫ w, raw γ (f t).val v w = a t v :=
  ((h.spatial ht).raw_marginal v).trans (h.equation t ht v).symm

end KacLandau
end

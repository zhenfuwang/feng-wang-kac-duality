import KacLandau.ZeroSet

/-!
# The ordered collision kernel of Feng–Wang, §2.1

The sum in the duality identity runs over ordered pairs. Its kernel differs
from the centered kernel of the product defect by an antisymmetric term.
Keeping that term matters when estimating the kernel itself in Proposition 2.2.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

/-- The numerator of the second derivative term at the first velocity. -/
def directedHessian (γ : ℝ) (P : PDF Velocity) (z : Velocity × Velocity) :=
  contract (diffusion γ (z.1 - z.2)) (hess P.val z.1)

/-- The first-velocity second derivative term, normalized by the density. -/
def directedRatio (γ : ℝ) (P : PDF Velocity) (z : Velocity × Velocity) :=
  directedHessian γ P z / P z.1

/-- The test function V_f of §2.1. Here a is the time derivative of P.
The quotient convention at zeros is immaterial for the two weighted estimates.
See `Reference.directedKernel_eq` for its expression in spatial derivatives. -/
def directedKernel (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ) (z : Velocity × Velocity) :=
  score P a z.1 - (ratio γ P z + directedRatio γ P z - directedRatio γ P z.swap) / 2

section SpatialFormula

variable (γ : ℝ) (P : PDF Velocity) (v w : Velocity)

theorem diffusion_form_symm (z : Velocity) (u r : Vec) :
    form (diffusion γ z) u r = form (diffusion γ z) r u := by
  unfold form contract outer
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [diffusion_symm γ z j i, mul_comm (u j)]

theorem ratio_expansion (hv : P v ≠ 0) (hw : P w ≠ 0) :
    ratio γ P (v,w) = directedRatio γ P (v,w) + directedRatio γ P (w,v) -
      2 * form (diffusion γ (v-w)) (fun i => grad P.val v i / P v)
        (fun i => grad P.val w i / P w) +
      2 * dot (drift γ (v-w)) (fun i => grad P.val v i / P v - grad P.val w i / P w) := by
  let p (x : Velocity) : Vec := fun i => grad P.val x i / P x
  let A := diffusion γ (v-w)
  have e : diffusion γ (w-v) = A := by
    funext i j
    rw [← neg_sub v w,diffusion_neg]
  have d : contract A (pairHess P.val v w) / (P v * P w) =
      contract A (hess P.val v) / P v + contract A (hess P.val w) / P w -
        form A (p v) (p w) - form A (p w) (p v) := by
    simp only [contract,form,outer,sum_div,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold pairHess p
    field_simp
  rw [show form A (p w) (p v) = form A (p v) (p w) from
    diffusion_form_symm γ (v-w) (p w) (p v)] at d
  have b : dot (drift γ (v-w)) (pairGrad P.val v w) / (P v * P w) =
      dot (drift γ (v-w)) (fun i => p v i - p w i) := by
    rw [dot,dot,sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold pairGrad p
    field_simp
  simp only [ratio,raw,pairOp,directedRatio,directedHessian,e,add_div,mul_div_assoc,b]
  change contract A (pairHess P.val v w) / (P v * P w) + _ = _
  rw [d]
  dsimp only [A,p]
  ring

variable {γ} {f : Curve} {a : ScalarField} {t : ℝ}

/-- Formula for the nonsymmetric V_f on the positive-density set, using the
nondivergence form of the Landau equation and ∇log f = ∇f / f. -/
theorem Reference.directedKernel_eq (h : Reference γ f a) (ht : 0 < t)
    (hv : 0 < f t v) (hw : 0 < f t w) :
    directedKernel γ (f t) (a t) (v,w) =
      -contract (diffusion γ (v-w)) (fun i j =>
        hess (f t).val v i j / f t v -
          (grad (f t).val v i / f t v) * (grad (f t).val w j / f t w)) -
      dot (drift γ (v-w)) (fun i =>
        grad (f t).val v i / f t v - grad (f t).val w i / f t w) +
      contract (aBar γ (f t).val v) (fun i j => hess (f t).val v i j / f t v) -
      cBar γ (f t).val v := by
  have m : score (f t) (a t) v =
      contract (aBar γ (f t).val v) (hess (f t).val v) / f t v - cBar γ (f t).val v := by
    rw [score,h.equation t ht,(h.spatial ht).nondiv,sub_div,mul_div_cancel_right₀ _ hv.ne']
  rw [directedKernel,ratio_expansion γ (f t) v w hv.ne' hw.ne']
  simp only [Prod.swap_prod_mk,m,directedRatio,directedHessian,
    form,outer,contract,mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div]
  ring

end SpatialFormula

variable (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)

theorem directedKernel_diag (v : Velocity) :
    directedKernel γ P a (v,v) = score P a v := by
  simp [directedKernel,ratio,raw,pairOp,contract,dot]

theorem directedKernel_symm (v w : Velocity) :
    (directedKernel γ P a (v,w) + directedKernel γ P a (w,v)) / 2 =
      collisionKernel γ P a (v,w) := by
  have r : ratio γ P (w,v) = ratio γ P (v,w) := by
    simp only [ratio,raw_symm γ P.val w v,mul_comm (P w)]
  simp only [directedKernel,Prod.swap_prod_mk,collisionKernel,centeredKernel,r]
  ring

/-- Ordered-pair sum, including all diagonal terms. -/
theorem directedKernel_sum {n : ℕ} (x : Config n) :
    (∑ i, ∑ j, directedKernel γ P a (x i,x j)) / (n:ℝ) =
      defect (collisionKernel γ P a) (score P a) x := by
  let V (i j : Fin n) := directedKernel γ P a (x i,x j)
  have e (i j : Fin n) : (V i j + V j i) / 2 =
      off (collisionKernel γ P a) i j x + if i = j then score P a (x i) else 0 := by
    by_cases g : i = j
    · subst j
      simp only [V,directedKernel_diag,off,↓reduceIte]
      ring
    simp only [V,directedKernel_symm,off,g,↓reduceIte,add_zero]
  have q : (∑ i, ∑ j, (V i j + V j i) / 2) = ∑ i, ∑ j, V i j := by
    simp only [← sum_div,sum_add_distrib]
    rw [sum_comm (f := fun i j => V j i)]
    ring
  change (∑ i, ∑ j, V i j) / (n:ℝ) = _
  rw [← q]
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,add_div,defect,pairSum,empirical]

/-- The ordered kernel in §2.1 gives the full tensor defect without a
strict-positivity assumption, including on the zero set of the density. -/
theorem directed_tensor_defect {f : Curve} {d : ScalarField} {t : ℝ}
    (h : Reference γ f d) (ht : 0 < t) (n : ℕ) :
    ∀ᵐ x : Config n, tensorDot n (f t).val (d t) x -
      landauMaster γ n ((f t).tensor n).val x =
        (f t).tensor n x *
          ((∑ i, ∑ j, directedKernel γ (f t) (d t) (x i,x j)) / (n:ℝ)) := by
  simp only [directedKernel_sum]
  exact tensor_defect γ (f t) (d t) (h.profile ht)
    (ae_of_all _ (h.supp ht)) (h.support ht) n

end KacLandau
end

import KacLandau.DirectedKernel
import KacLandau.WeakForm

/-!
# Both cancellations for the ordered test function of §2.1

The Hessian in the *second* variable has mean c̄(v). To justify division
at a zero of f we use the support of the unnormalized pair operator and
the vanishing of the gradient at a minimum.
-/

noncomputable section
open MeasureTheory Finset Filter
namespace KacLandau

variable {γ : ℝ} {P : PDF Velocity} {v w : Velocity}

theorem directedHessian_zero (hv : P v ≠ 0) (hw : P w = 0)
    (r : raw γ P.val w v = 0) : directedHessian γ P (w,v) = 0 := by
  have m : IsLocalMin P.val w := Eventually.of_forall fun x => hw.le.trans (P.nonneg x)
  have d (i) : grad P.val w i = 0 := by rw [grad,dir,m.fderiv_eq_zero]; rfl
  have e : raw γ P.val w v = P v * directedHessian γ P (w,v) := by
    simp only [raw,pairOp,pairHess,pairGrad,hw,d,zero_mul,mul_zero,add_zero,sub_zero,
      contract,dot,directedHessian,sum_const_zero,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  exact (mul_eq_zero.mp (e.symm.trans r)).resolve_left hv

theorem Spatial.directedRatio_first (h : Spatial γ P.val) (v : Velocity) :
    Integrable (fun w => directedRatio γ P (v,w)) P.prob ∧
    (∫ w, directedRatio γ P (v,w) ∂P.prob) =
      contract (aBar γ P.val v) (hess P.val v) / P v := by
  have k (i j : Axis) :
      Integrable (fun w => diffusion γ (v-w) i j * hess P.val v i j) P.prob :=
    ((h.ma i j).inner_int h.rap v).mul_const _
  have u (i : Axis) :
      Integrable (fun w => ∑ j, diffusion γ (v-w) i j * hess P.val v i j) P.prob :=
    integrable_finsetSum univ fun j _ => k i j
  refine ⟨(integrable_finsetSum univ (fun i _ => u i)).div_const (P v),?_⟩
  simp only [directedRatio,directedHessian,contract]
  rw [integral_div,integral_finsetSum _ fun i _ => u i]
  simp only [integral_finsetSum _ (fun j _ => k _ j),integral_mul_const,aBar,← Mild.inner]

theorem Spatial.directedHessian_second (h : Spatial γ P.val) (v : Velocity) :
    Integrable (fun w => directedHessian γ P (w,v)) ∧
    (∫ w, directedHessian γ P (w,v)) = cBar γ P.val v := by
  have e (w) : directedHessian γ P (w,v) =
      ∑ i, ∑ j, diffusion γ (v-w) i j * hess P.val w i j := by
    unfold directedHessian contract
    rw [← neg_sub v w]
    simp only [diffusion_neg]
  have k (i j : Axis) : Integrable (fun w => diffusion γ (v-w) i j * hess P.val w i j) :=
    (h.ma i j).int' (h.hess i j) v
  have u (i : Axis) : Integrable (fun w => ∑ j, diffusion γ (v-w) i j * hess P.val w i j) :=
    integrable_finsetSum univ fun j _ => k i j
  simp only [e]
  refine ⟨integrable_finsetSum univ (fun i _ => u i),?_⟩
  rw [integral_finsetSum _ fun i _ => u i,← h.traceA v]
  simp only [integral_finsetSum _ (fun j _ => k _ j),convolve_eq]

namespace Reference

variable {t : ℝ} {f : Curve} {a : ScalarField}
    (h : Reference γ f a) (ht : 0 < t)
include h ht

theorem directedRatio_second :
    ∀ᵐ v ∂(f t).prob, Integrable (fun w => directedRatio γ (f t) (w,v)) (f t).prob ∧
    (∫ w, directedRatio γ (f t) (w,v) ∂(f t).prob) = cBar γ (f t).val v := by
  have z := (Measure.measurePreserving_swap (μ := (volume : Measure Velocity))
    (ν := volume)).quasiMeasurePreserving.ae (h.raw_zero ht)
  filter_upwards [(f t).prob_pos,(f t).ac.ae_le (Measure.ae_ae_of_ae_prod z)] with v hv j
  have e : ∀ᵐ w, f t w * directedRatio γ (f t) (w,v) = directedHessian γ (f t) (w,v) := by
    filter_upwards [j] with w hw
    by_cases b : f t w = 0
    · rw [b,zero_mul,directedHessian_zero hv.ne' b (hw b)]
    exact mul_div_cancel₀ _ b
  obtain ⟨k,r⟩ := (h.spatial ht).directedHessian_second v
  rw [PDF.expect_int,PDF.expect]
  exact ⟨k.congr (e.mono fun _ hx => hx.symm),(integral_congr_ae e).trans r⟩

/-- The two projections of V_f vanish at every positive time. All sections
integrated in these identities are integrable for almost every fixed v. -/
theorem directed_cancellation :
    ∀ᵐ v ∂(f t).prob,
      Integrable (fun w => directedKernel γ (f t) (a t) (v,w)) (f t).prob ∧
      Integrable (fun w => directedKernel γ (f t) (a t) (w,v)) (f t).prob ∧
      (∫ w, directedKernel γ (f t) (a t) (v,w) ∂(f t).prob) = 0 ∧
      (∫ w, directedKernel γ (f t) (a t) (w,v) ∂(f t).prob) = 0 := by
  filter_upwards [(f t).prob_pos,h.directedRatio_second ht,
    marginal_ratio (h.support ht) (h.marginal ht),
    (f t).ac.ae_le (Measure.ae_ae_of_ae_prod (h.support ht))] with v hv b m r
  let P := f t
  have i : Integrable (fun w => ratio γ P (v,w)) P.prob := by
    rw [PDF.expect_int]
    refine (((h.spatial ht).raw_int v).div_const (P v)).congr ?_
    filter_upwards [r] with w hw
    rw [div_eq_iff hv.ne',← hw]
    ring
  have j : Integrable (score P (a t)) P.prob := by
    rw [PDF.expect_int]
    exact (h.dt.at_time ht).integrable.congr (ae_of_all _ fun _ => (h.supp ht _).symm)
  have z : (∫ w, score P (a t) w ∂P.prob) = 0 := by
    rw [PDF.expect,integral_congr_ae (ae_of_all _ (h.supp ht)),h.zero_mass ht]
  have e : score P (a t) v = contract (aBar γ P.val v) (hess P.val v) / P v -
      cBar γ P.val v := by
    rw [score,h.equation t ht,(h.spatial ht).nondiv,sub_div,mul_div_cancel_right₀ _ hv.ne']
  have y (w) : ratio γ P (w,v) = ratio γ P (v,w) := by
    simp only [ratio,raw_symm γ P.val w v,mul_comm (P w)]
  obtain ⟨c,d⟩ := (h.spatial ht).directedRatio_first v
  obtain ⟨k,l⟩ := b
  change ∫ w, ratio γ P (v,w) ∂P.prob = score P (a t) v at m
  change Integrable (fun w => directedKernel γ P (a t) (v,w)) P.prob ∧
    Integrable (fun w => directedKernel γ P (a t) (w,v)) P.prob ∧
    (∫ w, directedKernel γ P (a t) (v,w) ∂P.prob) = 0 ∧
    (∫ w, directedKernel γ P (a t) (w,v) ∂P.prob) = 0
  simp only [directedKernel,Prod.swap_prod_mk,y]
  have u := ((i.add c).sub k).div_const 2
  have s := ((i.add k).sub c).div_const 2
  refine ⟨(integrable_const _).sub u,j.sub s,?_,?_⟩
  · erw [integral_sub (integrable_const _) u,integral_const,integral_div,integral_sub' (i.add c) k,
      integral_add' i c,m,d,l]
    simp only [probReal_univ,one_smul]
    linarith only [e]
  erw [integral_sub j s,integral_div,integral_sub' (i.add k) c,
    integral_add' i k,m,d,l,z]
  linarith only [e]

end Reference
end KacLandau
end

import KacLandau.SDEDriverGaussian

/-!
# Conditional Gaussianity of the independent Wiener contribution

For almost every particle trajectory, every fixed Wiener integral is
Gaussian under the auxiliary product measure. This concerns the residual
contribution. The observed contribution still enters the characteristic
function of the completed process.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}

theorem gaussian_closure {x : Lp ℝ 2 (source n μ)}
    (h : x ∈ (Submodule.span ℝ (range fun a : Pulse n Ω => a.K μ)).topologicalClosure) :
    ∀ᵐ q ∂μ, HasGaussianLaw (fun w => x (q,w)) (ν n) := by
  obtain ⟨y,u,l⟩ := mem_closure_iff_seq_limit.mp h
  let err (k : ℕ) (q : Ω) := ∫ w, (y k (q,w) - x (q,w)) ^ 2 ∂ν n
  have i (k : ℕ) : Integrable (fun z => (y k z - x z)^2) (source n μ) :=
    ((Lp.memLp _).sub (Lp.memLp _)).integrable_sq
  have r (k : ℕ) : Integrable (err k) μ := (i k).integral_prod_left
  let E (k) := (r k).toL1 _
  have z : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have a := (tendsto_iff_norm_sub_tendsto_zero.mp l).pow 2
    rw [zero_pow (by decide : 2 ≠ (0:ℕ))] at a
    refine a.congr' (Eventually.of_forall fun k => ?_)
    change ‖y k - x‖ ^ 2 = ‖E k‖
    rw [L1.norm_eq_integral_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine Eq.trans (b := ∫ q, err k q ∂μ) ?_ ?_
    · refine Eq.trans ?_ (integral_prod _ (i k))
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (y k) x] with q eq
      rw [eq,Pi.sub_apply,Real.inner_apply,sq]
    · apply integral_congr_ae
      filter_upwards [(r k).coeFn_toL1] with q eq
      change err k q = ‖(r k).toL1 _ q‖
      rw [eq,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ err k q from
        integral_nonneg fun _ => sq_nonneg _)]
  obtain ⟨m,_,e⟩ := (tendstoInMeasure_of_tendsto_Lp z).exists_seq_tendsto_ae
  have j := (Lp.memLp x).integrable_sq.prod_right_ae
  filter_upwards [e,j,ae_all_iff.mpr (fun k => (r (m k)).coeFn_toL1),
    Lp.coeFn_zero ℝ 1 μ,ae_all_iff.mpr fun k => linearW_span (u (m k))] with q b d g h a
  refine gaussian_limit (fun k => (a k).gaussian)
    ((memLp_two_iff_integrable_sq
      (show Measurable (fun w => x (q,w)) from (Lp.stronglyMeasurable x).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr d) ?_
  unfold E at b
  simp only [g,h,Pi.zero_apply] at b
  exact b

namespace WienerIntegral
variable (L : WienerIntegral n μ)

theorem conditional_gaussian (x : NoiseSpace n μ) :
    ∀ᵐ q ∂μ, HasGaussianLaw (fun w => L.J x (q,w)) (ν n) := by
  apply gaussian_closure
  let p : NoiseSpace n μ × Lp ℝ 2 (source n μ) →L[ℝ] Lp ℝ 2 (source n μ) :=
    ContinuousLinearMap.snd _ _ _
  let G := Submodule.span ℝ (range (fun a : Pulse n Ω => (a.H μ,a.K μ)))
  let S := Submodule.span ℝ (range (fun a : Pulse n Ω => a.K μ))
  have k : G.map p.toLinearMap ≤ S := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span (mem_range_self a)
  exact Submodule.topologicalClosure_mono k
    (Submodule.topologicalClosure_map p G
      (show L.J x ∈ Submodule.map p.toLinearMap G.topologicalClosure from
        ⟨_,L.graph x,rfl⟩))

theorem conditional_zero (x : NoiseSpace n μ) :
    ∀ᵐ q ∂μ, (∫ w, L.J x (q,w) ∂ν n) = 0 := by
  have a : Integrable (L.J x : Source n Ω → ℝ) (source n μ) :=
    (Lp.memLp _).integrable (by norm_num)
  refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero a.integral_prod_left ?_
  intro B b _
  have u := L.orthogonal (Lp.const 2 μ (1:ℝ)) (cut (measurable_snd b) x)
  rw [lift_one,inner_one,L.locality b,integral_congr_ae (cut_ae _ _),
    integral_indicator (measurable_fst b)] at u
  erw [show (Prod.fst ⁻¹' B : Set (Source n Ω)) = B ×ˢ univ by ext; simp,
    setIntegral_prod (L.J x : Source n Ω → ℝ) a.integrableOn] at u
  simpa only [setIntegral_univ] using u

theorem conditional_characteristic (x : NoiseSpace n μ) :
    ∀ᵐ q ∂μ, ∀ r : ℝ, charFun ((ν n).map (fun w => L.J x (q,w))) r =
      Complex.exp (-(r:ℂ)^2 * (∫ w, (L.J x (q,w))^2 ∂ν n : ℝ) / 2) := by
  filter_upwards [L.conditional_gaussian x,L.conditional_zero x] with q g a
  intro r
  rw [g.charFun_map_eq]
  simp only [Real.inner_apply,integral_const_mul,variance_const_mul,variance_eq_sub g.memLp_two,
    a,Pi.pow_apply]
  push_cast
  ring_nf

end WienerIntegral
end KacLandau.SDE.Driver
end

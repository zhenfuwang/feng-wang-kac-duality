import KacLandau.SDEDriverMean

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}

abbrev ν (n : ℕ) := productLaw n Wiener.law

theorem joint_gaussian (I : Finset ℝ≥0) (n : ℕ) :
    HasGaussianLaw (fun w => fun c : Channel n => fun i : I =>
      driver Wiener.version c i w) (ν n) := by
  let Y (c : Channel n) (w : Samples n Wiener.Path) := I.restrict (fun t => driver Wiener.version c t w)
  have h : iIndepFun Y (ν n) :=
    (Wiener.paths n).comp (fun _ => I.restrict) (fun _ => Measurable.of_eval
      (fun i => measurable_pi_apply _))
  exact h.hasGaussianLaw fun c =>
    (driver_brownian Wiener.brownian c).isGaussianProcess.hasGaussianLaw I

def linearW (n : ℕ) (Y : Samples n Wiener.Path → ℝ) : Prop :=
  ∃ (I : Finset ℝ≥0) (L : (Channel n → I → ℝ) →L[ℝ] ℝ),
    ∀ᵐ w ∂ν n, Y w = L (fun c i => driver Wiener.version c i w)

theorem linearW.gaussian {Y : Samples n Wiener.Path → ℝ} (l : linearW n Y) :
    HasGaussianLaw Y (ν n) := by
  obtain ⟨I,L,e⟩ := l
  exact ((joint_gaussian I n).map L).congr (e.mono fun _ a => a.symm)

theorem linearW.add {Y Z : Samples n Wiener.Path → ℝ} (l : linearW n Y)
    (k : linearW n Z) : linearW n (fun w => Y w + Z w) := by
  classical
  obtain ⟨I,L,e⟩ := l
  obtain ⟨J,K,r⟩ := k
  let U := I ∪ J
  let p (S : Finset ℝ≥0) (h : S ⊆ U) : (Channel n → U → ℝ) →L[ℝ] (Channel n → S → ℝ) :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ)
        ⟨i,h i.2⟩).comp (ContinuousLinearMap.proj c)
  refine ⟨U,L.comp (p I Finset.subset_union_left) + K.comp (p J Finset.subset_union_right),?_⟩
  filter_upwards [e,r] with w ew rw
  rw [ew,rw]
  rfl

theorem linearW_span {x : Lp ℝ 2 (source n μ)}
    (h : x ∈ Submodule.span ℝ (range fun a : Pulse n Ω => a.K μ)) :
    ∀ᵐ q ∂μ, linearW n (fun w => x (q,w)) := by
  classical
  induction h using Submodule.span_induction with
  | mem _ g =>
    obtain ⟨a,rfl⟩ := g
    filter_upwards [Measure.ae_ae_of_ae_prod (a.sample_mem μ).coeFn_toLp] with q eq
    let S : Finset ℝ≥0 := {a.t}
    let L : (Channel n → S → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ)
        ⟨a.t,by simp [S]⟩).comp (ContinuousLinearMap.proj a.c)
    by_cases h : q ∈ a.B
    · refine ⟨S,L,?_⟩
      filter_upwards [eq] with w e
      rw [Pulse.K,e,Pulse.sample,indicator_of_mem (show (q,w) ∈ Prod.fst ⁻¹' a.B from h)]
      rfl
    · refine ⟨S,0,?_⟩
      filter_upwards [eq] with w e
      rw [Pulse.K,e,Pulse.sample,indicator_of_notMem (show (q,w) ∉ Prod.fst ⁻¹' a.B from h)]
      rfl
  | zero =>
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (source n μ))] with q e
    exact ⟨∅,0,e⟩
  | add x y _ _ u v =>
    filter_upwards [u,v,Measure.ae_ae_of_ae_prod (Lp.coeFn_add x y)] with q h k e
    obtain ⟨I,L,r⟩ := h.add k
    exact ⟨I,L,by filter_upwards [e,r] with w a b; exact a.trans b⟩
  | smul c x _ u =>
    filter_upwards [u,Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c x)] with q h e
    obtain ⟨I,L,r⟩ := h
    refine ⟨I,c • L,?_⟩
    filter_upwards [e,r] with w a b
    exact a.trans (congrArg (c • ·) b)
omit [IsProbabilityMeasure μ] in
theorem scalar_sq {f : Ω → ℝ} (a : MemLp f 2 μ) :
    (∫ q, f q ^ 2 ∂μ) = ‖a.toLp _‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp] with q e
  rw [e,Real.inner_apply,sq]

theorem gaussian_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : ∀ n, HasGaussianLaw (f n) μ) (a : MemLp g 2 μ)
    (e : Tendsto (fun n => ∫ q, (f n q - g q)^2 ∂μ) atTop (𝓝 0)) :
    HasGaussianLaw g μ := by
  let x (n) := (h n).memLp_two.toLp _
  let y := a.toLp _
  have z : Tendsto x atTop (𝓝 y) := by
    have q := e.sqrt
    rw [Real.sqrt_zero] at q
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine q.congr' (Eventually.of_forall fun n => ?_)
    have u := (h n).memLp_two.sub a
    erw [scalar_sq u,Real.sqrt_sq (norm_nonneg _),MemLp.toLp_sub]
  have m : Tendsto (fun n => ∫ q, f n q ∂μ) atTop (𝓝 (∫ q, g q ∂μ)) := by
    have k := (tendsto_const_nhds (x := Lp.const 2 μ (1:ℝ))).inner (𝕜 := ℝ) z
    rw [inner_one,integral_congr_ae a.coeFn_toLp] at k
    refine k.congr' (Eventually.of_forall fun n => ?_)
    rw [inner_one]
    exact integral_congr_ae (h n).memLp_two.coeFn_toLp
  have v : Tendsto (fun n => variance (f n) μ) atTop (𝓝 (variance g μ)) := by
    simp_rw [variance_eq_sub a,variance_eq_sub (h _).memLp_two,Pi.pow_apply,
      scalar_sq a,scalar_sq (h _).memLp_two]
    exact (z.norm.pow 2).sub (m.pow 2)
  obtain ⟨k,mk,hk⟩ := (tendstoInMeasure_of_tendsto_Lp z).exists_seq_tendsto_ae
  have ae : ∀ᵐ q ∂μ, Tendsto (fun n => f (k n) q) atTop (𝓝 (g q)) := by
    filter_upwards [hk,a.coeFn_toLp,ae_all_iff.mpr
      (fun n => (h (k n)).memLp_two.coeFn_toLp)] with q b c d
    unfold x y at b
    simp only [c,d] at b
    exact b
  refine (hasGaussianLaw_iff_charFun_map_eq a.aemeasurable).mpr fun t => ?_
  have w : Tendsto (fun n => charFun (μ.map (f (k n))) t) atTop
      (𝓝 (charFun (μ.map g) t)) := by
    let F (r : ℝ) := Complex.exp ((t:ℂ) * r * Complex.I)
    have c : Continuous F := by unfold F; fun_prop
    have b (n : ℕ) : charFun (μ.map (f (k n))) t = ∫ q, F (f (k n) q) ∂μ := by
      rw [charFun_apply_real,integral_map (h _).aemeasurable c.aestronglyMeasurable]
    simp_rw [b]
    rw [charFun_apply_real,integral_map a.aemeasurable c.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun _ => (c.measurable.comp_aemeasurable (h _).aemeasurable).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun q => ?_)
      (ae.mono fun _ r => (c.tendsto _).comp r)
    simp [F,Complex.norm_exp]
  refine tendsto_nhds_unique w ?_
  simp_rw [(h _).charFun_map_eq,Real.inner_apply]
  simp_rw [integral_const_mul,variance_const_mul]
  exact (((((m.comp mk.tendsto_atTop).const_mul t).ofReal).mul_const Complex.I).sub
    ((((v.comp mk.tendsto_atTop).const_mul (t^2)).ofReal).div_const 2)).cexp

end KacLandau.SDE.Driver
end

import KacLandau.SDEDriverCondition

/-!
# Product-space channel representation for the continuous particle solution

An independent Brownian array supplies the missing directions. The map
from channel integrands to gains is isometric on positive-time pulses,
is local for predictable events of the particle process, and reproduces
every compact test martingale. The conditional characteristic function
below integrates out the auxiliary Wiener variable. Establishing the
Gaussian increment law of the completed channels themselves requires a
further argument for the observed component.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem conditional_variance {x : NoiseSpace n μ} (h : L.R x = 0) :
    ∀ᵐ q ∂μ, (∫ w, (L.J x (q,w))^2 ∂ν n) = ∫ r : ℝ, ‖x (r,q)‖ ^ 2 := by
  have u := (Lp.memLp (L.J x)).integrable_sq
  have i := (Lp.memLp x).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ u.integral_prod_left i.integral_prod_right ?_
  intro B b _
  have e := L.covariance (cut (measurable_snd b) x) x
  rw [h,inner_zero_right,add_zero,L.locality b,L2.inner_def,L2.inner_def] at e
  have a : (∫ q, ⟪cut (measurable_fst b) (L.J x) q,L.J x q⟫ ∂source n μ) =
      (∫ q in B ×ˢ univ, (L.J x q)^2 ∂source n μ) := by
    rw [← integral_indicator (b.prod MeasurableSet.univ)]
    apply integral_congr_ae
    filter_upwards [cut_ae (measurable_fst b) (L.J x)] with q eq
    rw [eq]
    by_cases k : q.1 ∈ B <;> simp [k,sq]
  have d : (∫ q, ⟪cut (measurable_snd b) x q,x q⟫ ∂((volume : Measure ℝ).prod μ)) =
      ∫ q in univ ×ˢ B, ‖x q‖^2 ∂((volume : Measure ℝ).prod μ) := by
    rw [← integral_indicator (MeasurableSet.univ.prod b)]
    apply integral_congr_ae
    filter_upwards [cut_ae (measurable_snd b) x] with q eq
    rw [eq]
    by_cases k : q.2 ∈ B <;> simp [k]
  rw [a,d,← Measure.prod_restrict,Measure.restrict_univ,
    integral_prod_symm _ (i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))] at e
  erw [setIntegral_prod _ u.integrableOn] at e
  simpa only [setIntegral_univ] using e

theorem conditional_fourier (a : Pulse n Ω) :
    ∀ᵐ q ∂μ, ∀ r : ℝ,
      charFun ((ν n).map (fun w => L.completed I (a.H μ) (q,w))) r =
      Complex.exp (r * (I.integral (a.H μ) q : ℂ) * Complex.I) *
        Complex.exp (-(r:ℂ)^2 * (∫ t : ℝ, ‖I.residual (a.H μ) (t,q)‖^2 : ℝ) / 2) := by
  let x := I.residual (a.H μ)
  let y := I.integral (a.H μ)
  have k : (L.completed I (a.H μ) : Source n Ω → ℝ) =ᵐ[source n μ]
      (fun z => y z.1 + L.J x z) := by
    rw [completed_apply]
    have g : (Pulse.lift (n := n) μ y : Source n Ω → ℝ) =ᵐ[source n μ]
        (fun q => y q.1) := Lp.coeFn_compMeasurePreserving _ measurePreserving_fst
    exact (Lp.coeFn_add _ _).trans (g.add EventuallyEq.rfl)
  filter_upwards [L.conditional_characteristic x,Measure.ae_ae_of_ae_prod k,
    L.conditional_variance (L.residual_supported I a)] with q c e d
  intro r
  have j : Measurable (fun w => L.J x (q,w)) :=
    (Lp.stronglyMeasurable _).measurable.comp (measurable_const.prodMk measurable_id)
  have z : Measurable (fun w => L.completed I (a.H μ) (q,w)) :=
    (Lp.stronglyMeasurable _).measurable.comp (measurable_const.prodMk measurable_id)
  rw [← d,← c r,charFun_apply_real,charFun_apply_real,integral_map z.aemeasurable
    (by fun_prop),integral_map j.aemeasurable (by fun_prop),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e] with w hw
  rw [hw,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem observable_increment (f : Config n → ℝ) (d : ContDiff ℝ 2 f)
    (j : HasCompactSupport f) {s t : ℝ≥0} (l : s ≤ t) :
    let a : Elementary n (Past X m) := ⟨s,t,l,univ,MeasurableSet.univ,f,d,j⟩
    ∀ᵐ z ∂source n μ, L.completed I (A.source a) z =
      Approx.observableMartingale γ X f t z.1 - Approx.observableMartingale γ X f s z.1 := by
  intro a
  rw [L.representation]
  have h : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  have e : (Pulse.lift (n := n) μ (A.target a) : Source n Ω → ℝ) =ᵐ[source n μ]
      (fun q => A.target a q.1) := Lp.coeFn_compMeasurePreserving _ h
  filter_upwards [e,h.quasiMeasurePreserving.tendsto_ae.eventually (A.gain_mem a).coeFn_toLp]
    with z b c
  rw [b,target,c]
  simp [Elementary.gain,a]

end WienerIntegral

/-- The same enlarged probability space carries the continuous solution,
the independent Wiener factor and the completed channel process. -/
theorem exists_completed_process {P : PDF Velocity} {M T : ℝ}
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Approx.Trajectory n)) (F : ℝ → PDF (Config n))
      (X : ℝ≥0 → Approx.Trajectory n → Config n) (m : ∀ t, StronglyMeasurable (X t))
      (A : MartingaleSystem γ X m (Q : Measure (Approx.Trajectory n)))
      (I : IntegralDecomposition A) (L : WienerIntegral n (Q : Measure (Approx.Trajectory n))),
      let μ := (Q : Measure (Approx.Trajectory n))
      Approx.PathSolution γ T M P Q F ∧
      HasLaw (fun z => X 0 z.1) (law n P.prob) (source n μ) ∧
      (∀ t : ℝ≥0, HasLaw (fun z => X t z.1) (F t).prob (source n μ)) ∧
      (∀ q t, Approx.totals (X t q) = Approx.totals (X 0 q)) ∧
      (∀ a, L.completed I (A.source a) = Pulse.lift μ (A.target a)) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ B, MeasurableSet[Past X m s] B → ∀ c d : Channel n,
        (∫ q in Prod.fst ⁻¹' B, L.candidate I c t q - L.candidate I c s q ∂source n μ) = 0 ∧
        (∫ q in Prod.fst ⁻¹' B, (L.candidate I c t q - L.candidate I c s q) *
          (L.candidate I d t q - L.candidate I d s q) ∂source n μ) =
          μ.real B * (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫)) := by
  obtain ⟨Q,F,X,m,A,a,y,l,c,_,_,⟨I⟩⟩ := Approx.exists_isometric_process lo hi p b h n
  obtain ⟨L⟩ := exists_wiener_integral n (Q : Measure (Approx.Trajectory n))
  have z : MeasurePreserving Prod.fst (source n (Q : Measure (Approx.Trajectory n)))
      (Q : Measure (Approx.Trajectory n)) := measurePreserving_fst
  exact ⟨Q,F,X,m,A,I,L,a,y.comp z.hasLaw,fun t => (l t).comp z.hasLaw,c,
    L.representation I,fun _ _ u _ r i j => ⟨L.conditional_mean I i u r,
      L.conditional_covariance I i j u r⟩⟩

end KacLandau.SDE.Driver
end

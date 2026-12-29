import KacLandau.SDEDriverParticles

/-!
# Construction in the ordered notation of §1.2

The time marginals, the three-dimensional antisymmetric array, the
conditional second moments, and the ordered stochastic integrals all use
the same enlarged probability space. No Brownian characterization of the
completed array is a premise or conclusion of this theorem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MaxwellMolecules MartingaleSystem Approx
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem pairPath_measurable (i j : Fin n) (t : ℝ≥0) :
    Measurable (L.pairPath I i j t) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
  rcases lt_trichotomy i j with u|u|u
  · simp only [L.ordered_upper I u]
    exact (Lp.stronglyMeasurable _).measurable
  · subst j
    simp [ordered,oriented]
  · simp only [L.ordered_skew I j i,L.ordered_upper I u]
    exact (Lp.stronglyMeasurable _).measurable.neg

theorem ordered_test (d : ContDiff ℝ 2 f) (k : HasCompactSupport f)
    (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    ∃ v : NoiseSpace n μ,
      ((v : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
        (Ioc (s:ℝ) t ×ˢ B).indicator (fun z => testRow γ f (X z.1.toNNReal z.2))) ∧
      ((L.completed I v : Source n Ω → ℝ) =ᵐ[source n μ]
        (Prod.fst ⁻¹' B).indicator (fun z => f (X t z.1) - f (X s z.1) -
          ∫ r in Ioc (s:ℝ) t, generator γ n f (X r.toNNReal z.1))) := by
  let a : Elementary n (Past X m) := ⟨s,t,l,B,b,f,d,k⟩
  refine ⟨A.source a,test_exposure A a,?_⟩
  rw [L.representation]
  have h : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  have e : (Pulse.lift (n := n) μ (A.target a) : Source n Ω → ℝ) =ᵐ[source n μ]
      (fun q => A.target a q.1) := Lp.coeFn_compMeasurePreserving _ h
  filter_upwards [e,h.quasiMeasurePreserving.tendsto_ae.eventually (A.gain_mem a).coeFn_toLp,
    h.quasiMeasurePreserving.tendsto_ae.eventually (A.drift d k t).prod_left_ae]
    with z u v i
  rw [u,target,v,Elementary.gain]
  by_cases y : z.1 ∈ B
  · rw [indicator_of_mem (show z.1 ∈ a.B from y),
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' B from y)]
    have w := prim_gap i s.coe_nonneg (show (s:ℝ) ≤ t from l) le_rfl
    simp only [prim,along] at w
    simp only [a,Pi.sub_apply,observableMartingale,potential]
    linarith only [w]
  · rw [indicator_of_notMem (show z.1 ∉ a.B from y),
      indicator_of_notMem (show z ∉ Prod.fst ⁻¹' B from y)]

/-- Continuity here is in the mean-square norm. -/
theorem candidate_distance (c : Channel n) (s t : ℝ≥0) :
    dist (L.candidate I c t) (L.candidate I c s) = √(dist t s) := by
  wlog u : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm t s]
    exact this _ _ (le_of_not_ge u)
  rw [dist_eq_norm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    (show (s:ℝ) ≤ t from u)),← L.second_moment I c u]
  have e : (∫ q, (L.candidate I c t q - L.candidate I c s q)^2 ∂source n μ) =
      ‖L.candidate I c t - L.candidate I c s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s)] with q h
    rw [h,Real.inner_apply,Pi.sub_apply,sq]
  rw [e,Real.sqrt_sq (norm_nonneg _)]

theorem candidate_continuous (c : Channel n) : Continuous (L.candidate I c) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr
    fun ε p => ⟨ε^2,by positivity,fun x d => ?_⟩
  rw [L.candidate_distance I]
  exact (Real.sqrt_lt' p).mpr d

/-- At every finite partition the existing particle sums have the ordered
antisymmetric form. This identity does not take a partition limit. -/
theorem ordered_particle_sum (i : Fin n) (a : Axis) (t : ℝ) (k : ℕ) (q : Source n Ω) :
    particleSum γ (fun u z => X u.toNNReal z.1)
      (fun c v z => L.candidate I c v z) i a t k q =
      ∑ l : Fin (k+1), √(2 / (n:ℝ)) * ∑ j, ∑ r,
        sigma γ (X (SDE.mesh k t l).toNNReal q.1 i - X (SDE.mesh k t l).toNNReal q.1 j) a r *
          (L.pairPath I i j (SDE.mesh k t (l.val+1)).toNNReal q r -
            L.pairPath I i j (SDE.mesh k t l).toNNReal q r) := by
  simp only [particleSum,particleKick,L.ordered_increment I]
  rfl

end WienerIntegral

/-- The path, ordered noise, and integrated particle identities from
bounded factorized data for the full potential range. For each fixed
time the localized gains stabilize almost surely. -/
theorem exists_ordered_process {P : PDF Velocity} {M T : ℝ}
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n))
      (X : ℝ≥0 → Trajectory n → Config n) (m : ∀ t, StronglyMeasurable (X t))
      (A : MartingaleSystem γ X m (Q : Measure (Trajectory n)))
      (I : IntegralDecomposition A) (L : WienerIntegral n (Q : Measure (Trajectory n))),
      let μ := (Q : Measure (Trajectory n))
      let Z := L.pairPath I
      PathSolution γ T M P Q F ∧
      HasLaw (fun z => X 0 z.1) (law n P.prob) (source n μ) ∧
      (∀ t : ℝ≥0, HasLaw (fun z => X t z.1) (F t).prob (source n μ)) ∧
      (∀ q t, totals (X t q) = totals (X 0 q)) ∧
      (∀ i j t, Measurable (Z i j t)) ∧
      (∀ i j t q, Z j i t q = -Z i j t q) ∧
      (∀ᵐ q ∂source n μ, ∀ i j, Z i j 0 q = 0) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ B, MeasurableSet[Past X m s] B →
        ∀ (i j k l : Fin n) (a r : Axis),
        (∫ q in Prod.fst ⁻¹' B, Z i j t q a - Z i j s q a ∂source n μ) = 0 ∧
        (∫ q in Prod.fst ⁻¹' B, (Z i j t q a - Z i j s q a) *
          (Z k l t q r - Z k l s q r) ∂source n μ) =
          μ.real B * (((t:ℝ)-s) * delta i j k l a r)) ∧
      (∀ (i : Fin n) (a : Axis) (t : ℝ≥0), ∃ V : ℕ → NoiseSpace n μ,
        (∀ k, (V k : ℝ × Trajectory n → _) =ᵐ[((volume : Measure ℝ).prod μ)]
          (Ioc (0:ℝ) t ×ˢ univ).indicator (fun z =>
            shellCut k (X 0 z.2) • (√(2 / (n:ℝ)) • ∑ j, ∑ r,
              sigma γ (X z.1.toNNReal z.2 i - X z.1.toNNReal z.2 j) a r •
                pairDirection i j r))) ∧
        (∀ᵐ q ∂source n μ, ∀ᶠ k in atTop, L.completed I (V k) q =
          X t q.1 i a - X 0 q.1 i a -
          ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
            (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a)) := by
  obtain ⟨Q,F,X,m,A,I,L,g,y,r,z,_,_⟩ := exists_completed_process lo hi p b h n
  exact ⟨Q,F,X,m,A,I,L,g,y,r,z,L.pairPath_measurable I,L.pairPath_skew I,L.pairPath_start I,
    fun _ _ u _ j i k l w a b =>
      ⟨L.ordered_mean I i k a u j,L.ordered_covariance I i k l w a b u j⟩,
    L.particle_integral I z⟩

end KacLandau.SDE.Driver
end

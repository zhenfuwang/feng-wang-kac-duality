import KacLandau.SDEMartingaleHistory

/-!
# The martingale problem in the natural filtration

The compensated compact tests are martingales in Mathlib's sense.
A single measurable exceptional set is discarded to make every sample
path continuous. The natural filtration uses only the resulting process.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ} {φ : Config n → ℝ}

def potential {Ω : Type*} (γ : ℝ) (X : ℝ≥0 → Ω → Config n) (φ : Config n → ℝ)
    (t : ℝ≥0) (q : Ω) := ∫ u in Ioc (0:ℝ) t, generator γ n φ (X u.toNNReal q)

def observableMartingale {Ω : Type*} (γ : ℝ) (X : ℝ≥0 → Ω → Config n) (φ : Config n → ℝ)
    (t : ℝ≥0) (q : Ω) := φ (X t q) - potential γ X φ t q

private theorem stopped_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → Config n}
    (m : ∀ t, StronglyMeasurable (X t)) (c : ∀ q, Continuous (fun t => X t q))
    (t : ℝ≥0) (d : ContDiff ℝ 2 φ) :
    StronglyMeasurable[Filtration.natural X m t] (potential γ X φ t) := by
  let ℱ := Filtration.natural X m
  let Y (u : ℝ) (q : Ω) := X (min u.toNNReal t) q
  have y (u) : Measurable[ℱ t] (Y u) :=
    ((Filtration.stronglyAdapted_natural m (min u.toNNReal t)).mono
      (ℱ.mono (min_le_right _ _))).measurable
  have g (q) : Continuous (fun u => Y u q) :=
    (c q).comp (continuous_real_toNNReal.min continuous_const)
  have z := measurable_uncurry_of_continuous_of_measurable (u := Y) g y
  let _ : MeasurableSpace Ω := ℱ t
  have k := ((generator_meas (γ := γ) d).comp z).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) t))
  convert k using 1
  funext q
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have l : u.toNNReal ≤ t := by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr hu.2
  change generator γ n φ (X u.toNNReal q) = generator γ n φ (Y u q)
  simp only [Y,min_eq_left l]

theorem adapted_observable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → Config n}
    (m : ∀ t, StronglyMeasurable (X t)) (c : ∀ q, Continuous (fun t => X t q))
    (d : ContDiff ℝ 2 φ) :
    StronglyAdapted (Filtration.natural X m) (observableMartingale γ X φ) :=
  fun t => (d.continuous.comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural m t)).sub (stopped_meas m c t d)

theorem PathSolution.martingale_of_modification (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {X : ℝ≥0 → Trajectory n → Config n} (m : ∀ t, StronglyMeasurable (X t))
    (c : ∀ q, Continuous (fun t => X t q))
    (e : ∀ᵐ q ∂(Q : Measure (Trajectory n)), ∀ t, X t q = velocity t q)
    (d : ContDiff ℝ 2 φ) (j : HasCompactSupport φ) :
    Martingale (observableMartingale γ X φ) (Filtration.natural X m)
      (Q : Measure (Trajectory n)) := by
  let μ := (Q : Measure (Trajectory n))
  let L := observableMartingale γ X φ
  have int (t : ℝ≥0) : Integrable (L t) μ := by
    obtain ⟨C,k⟩ := j.exists_bound_of_continuous d.continuous
    have i : Integrable (φ ∘ X t) μ := (integrable_const C).mono'
      (d.continuous.comp_stronglyMeasurable (m t)).aestronglyMeasurable
      (ae_of_all _ fun q => k (X t q))
    refine i.sub (show Integrable (potential γ X φ t) μ from ?_)
    refine (a.generator_integrable b h lo hi le_rfl t d j).integral_prod_right.congr ?_
    filter_upwards [e] with q eq
    simp [potential,eq,V]
  have ad : StronglyAdapted (Filtration.natural X m) L := adapted_observable m c d
  refine ⟨ad,fun s t l => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
    ((Filtration.natural X m).le s) (int t) (fun _ _ _ => (int s).integrableOn)
    ?_ (ad s).aestronglyMeasurable)⟩
  have r : ∀ A, MeasurableSet[Filtration.natural X m s] A →
      (∫ q in A, (L t - L s) q ∂μ) = 0 := by
    refine natural_history m s ((int t).sub (int s)) ?_
    intro k u w cw
    let v (i : Fin k) : ℝ := (u i).val
    have g (i) : v i ∈ Icc (0:ℝ) s := ⟨(u i).val.coe_nonneg,(u i).property⟩
    refine Eq.trans ?_ (a.compensated_identity b h lo hi s.coe_nonneg
      (show (s:ℝ) ≤ t from l) k v g w cw φ d j)
    apply integral_congr_ae
    filter_upwards [e,(a.generator_integrable b h lo hi le_rfl t d j).prod_left_ae]
      with q eq iq
    let f := fun r : ℝ => generator γ n φ (V r q)
    have p : IntegrableOn f (Ioc (0:ℝ) t) := iq
    have o : (s:ℝ) ≤ t := l
    have dj : Disjoint (Ioc (0:ℝ) s) (Ioc (s:ℝ) t) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    have sum := setIntegral_union dj measurableSet_Ioc
      (p.mono_set (Ioc_subset_Ioc_right o)) (p.mono_set (Ioc_subset_Ioc_left s.coe_nonneg))
    rw [Ioc_union_Ioc_eq_Ioc s.coe_nonneg o] at sum
    unfold f V at sum
    simp only [L,Pi.sub_apply,observableMartingale,potential,eq,V,v,Real.toNNReal_coe,sum]
    ring
  intro A hA _
  have u := r A hA
  rw [integral_sub' (int t).integrableOn (int s).integrableOn] at u
  exact (sub_eq_zero.mp u).symm

/-- A solution of the martingale problem in the natural filtration, for
the full potential range. There is one process and one probability law
for all compact C² observables. -/
theorem exists_martingale_process (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n))
      (X : ℝ≥0 → Trajectory n → Config n) (m : ∀ t, StronglyMeasurable (X t)),
      PathSolution γ T M P Q F ∧
      ProbabilityTheory.HasLaw (X 0) (law n P.prob) (Q : Measure (Trajectory n)) ∧
      (∀ t : ℝ≥0, ProbabilityTheory.HasLaw (X t) (F t).prob (Q : Measure (Trajectory n))) ∧
      (∀ q, Continuous (fun t => X t q) ∧ ∀ t, totals (X t q) = totals (X 0 q)) ∧
      ∀ f : Config n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        Martingale (observableMartingale γ X f) (Filtration.natural X m)
          (Q : Measure (Trajectory n)) := by
  obtain ⟨Q,F,a,y,l,r,_⟩ := exists_continuous_process lo hi p b h n
  let μ := (Q : Measure (Trajectory n))
  let good (q : Trajectory n) := Continuous (fun t => V t q) ∧
    ∀ t ∈ Ici (0:ℝ), totals (V t q) = totals (V 0 q)
  let A := (toMeasurable μ {q | ¬good q})ᶜ
  have ma : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have pa : ∀ᵐ q ∂μ, q ∈ A := by
    rw [ae_iff]
    change μ Aᶜ = 0
    rw [show Aᶜ = toMeasurable μ {q | ¬good q} from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp r
  let X (t : ℝ≥0) := A.indicator (velocity t)
  have m (t) : StronglyMeasurable (X t) := ((velocity_meas t).indicator ma).stronglyMeasurable
  have e : ∀ᵐ q ∂μ, ∀ t, X t q = velocity t q :=
    pa.mono fun _ hq _ => indicator_of_mem hq _
  have u (t : ℝ≥0) : X t =ᵐ[μ] V t := by
    filter_upwards [e] with q eq
    simp only [eq,V,Real.toNNReal_coe]
  have c (q) : Continuous (fun t => X t q) ∧ ∀ t, totals (X t q) = totals (X 0 q) := by
    by_cases hq : q ∈ A
    · have g : good q := by
        by_contra z
        exact hq (subset_toMeasurable μ {q | ¬good q} z)
      have eq (t : ℝ≥0) : X t q = V t q := by
        simp only [X,indicator_of_mem hq,V,Real.toNNReal_coe]
      simp_rw [eq]
      exact ⟨g.1.comp NNReal.continuous_coe,fun t => g.2 _ t.coe_nonneg⟩
    · simp [X,indicator_of_notMem hq]
      exact continuous_const
  exact ⟨Q,F,X,m,a,y.congr (u 0),fun t => (l t t.coe_nonneg).congr (u t),c,
    fun _ d k => a.martingale_of_modification b h lo hi m (fun q => (c q).1) e d k⟩

end KacLandau.SDE.Approx
end

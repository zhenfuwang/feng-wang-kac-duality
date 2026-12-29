import KacLandau.SDEContinuityJoint

/-!
# Continuous particle paths for the integrated martingale identities

For -3 ≤ γ ≤ 1 there is a continuous modification of the canonical
particle process. The correlations of all finite histories are unchanged.
The construction uses neither uniqueness of the forward equation nor an
assumed Itô expansion.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

def V (t : ℝ) := velocity (n := n) t.toNNReal

theorem PathSolution.coordinate_eq (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {t : ℝ} (p : 0 ≤ t) : V t =ᵐ[(Q : Measure (Trajectory n))] eval t := by
  simpa only [V,Real.coe_toNNReal t p] using a.velocity_eq b h lo hi t.toNNReal

theorem PathSolution.continuous_paths (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    ∀ᵐ q ∂(Q : Measure (Trajectory n)), Continuous (fun t => V t q) ∧
      ∀ t ∈ Ici (0:ℝ), totals (V t q) = totals (V 0 q) := by
  obtain ⟨S,c,i,j⟩ := TopologicalSpace.exists_countable_dense_subset (Ici (0:ℝ))
  have y : ∀ᵐ q ∂(Q : Measure (Trajectory n)), ∀ t ∈ S,
      totals (V t q) = totals (V 0 q) := by
    refine (ae_ball_iff c).mpr fun t ht => ?_
    filter_upwards [a.coordinate_eq b h lo hi (i ht),a.coordinate_eq b h lo hi le_rfl,
      a.conservation_at t] with q u v w
    rw [u,v,w]
  filter_upwards [a.velocity_cont b h lo hi,y] with q z e
  have r : Continuous (fun t => V t q) := z.comp continuous_real_toNNReal
  have eq : EqOn (fun t => totals (V t q)) (fun _ => totals (V 0 q)) S := fun _ ht => e _ ht
  exact ⟨r,fun _ ht => eq.of_subset_closure (totals_cont.comp r).continuousOn
    continuousOn_const i j ht⟩

def HistoryIdentities (γ : ℝ) (μ : Measure (Trajectory n)) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ (k : ℕ) (u : Fin k → ℝ),
    (∀ i, u i ∈ Icc 0 s) → ∀ w : Test (Fin k → Config n), Continuous w.val →
    ∀ φ : Config n → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ q, (φ (V t q) - φ (V s q)) * w (fun i => V (u i) q) ∂μ) =
        ∫ r in Ioc s t, ∫ q, generator γ n φ (V r q) * w (fun i => V (u i) q) ∂μ

theorem PathSolution.histories (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    HistoryIdentities γ (Q : Measure (Trajectory n)) := by
  intro s t p l k u g w c φ d j
  have z : Continuous (fun q : Trajectory n => fun i => eval (u i) q) :=
    continuous_pi fun i => eval_cont _
  let v := w.comp z.measurable
  have r : Before s v := fun x y e => congrArg w.val (funext fun i => e _ (g i).2)
  have m := (a.martingale b h lo hi s t p l v (c.comp z) r φ d j).2
  have e : ∀ᵐ q ∂(Q : Measure (Trajectory n)), w (fun i => V (u i) q) = v q := by
    filter_upwards [ae_all_iff.mpr fun i => a.coordinate_eq b h lo hi (g i).1] with q eq
    exact congrArg w.val (funext eq)
  refine Eq.trans ?_ (m.trans ?_)
  · apply integral_congr_ae
    filter_upwards [e,a.coordinate_eq b h lo hi p,a.coordinate_eq b h lo hi (p.trans l)]
      with q eq es et
    rw [eq,es,et]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply integral_congr_ae
    filter_upwards [e,a.coordinate_eq b h lo hi (p.trans hr.1.le)] with q eq er
    rw [eq,er]

theorem exists_continuous_process (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n)),
      PathSolution γ T M P Q F ∧
      HasLaw (V 0) (law n P.prob) (Q : Measure (Trajectory n)) ∧
      (∀ t ∈ Ici (0:ℝ), HasLaw (V t) (F t).prob (Q : Measure (Trajectory n))) ∧
      (∀ᵐ q ∂(Q : Measure (Trajectory n)), Continuous (fun t => V t q) ∧
        ∀ t ∈ Ici (0:ℝ), totals (V t q) = totals (V 0 q)) ∧
      HistoryIdentities γ (Q : Measure (Trajectory n)) := by
  obtain ⟨Q,F,a,e,_⟩ := exists_martingale_law lo hi p b h n
  exact ⟨Q,F,a,e.congr (a.coordinate_eq b h lo hi le_rfl),
    fun t ht => (a.law t).hasLaw.congr (a.coordinate_eq b h lo hi ht),
    a.continuous_paths b h lo hi,a.histories b h lo hi⟩


theorem PathSolution.generator_integrable (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {s : ℝ} (p : 0 ≤ s) (t : ℝ)
    {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (j : HasCompactSupport φ) :
    Integrable (fun r : ℝ × Trajectory n => generator γ n φ (V r.1 r.2))
      ((volume.restrict (Ioc s t)).prod (Q : Measure (Trajectory n))) := by
  let μ := (Q : Measure (Trajectory n))
  have m := (generator_meas (γ := γ) d).comp velocity_joint
  have i := generator_int lo hi d j
  have y (u : ℝ) (hu : u ∈ Ioc s t) :
      MeasurePreserving (V u) μ (F u).prob := by
    have l := (a.law u).hasLaw.congr (a.coordinate_eq b h lo hi (p.trans hu.1.le))
    exact ⟨velocity_meas _,l.map_eq⟩
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨g⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    exact (y u hu).integrable_comp_of_integrable (g.expect_int i)
  · refine (integrable_const (M^n * lOne (generator γ n φ))).mono'
      m.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨g⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    change ‖∫ q, ‖generator γ n φ (V u q)‖ ∂μ‖ ≤ _
    simp_rw [Real.norm_eq_abs]
    rw [mp_int (y u hu) (g.expect_int i.abs),g.expect,abs_mul,abs_of_pos g.pos]
    refine mul_le_mul_of_nonneg_left ((pair_le i.abs g.test).trans ?_) g.pos.le
    simp [lOne]

/-- The compensator is integrated along the continuous paths before taking
the expectation against any continuous [0,1]-valued finite history. -/
theorem PathSolution.compensated_identity (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {s t : ℝ} (p : 0 ≤ s) (l : s ≤ t) (k : ℕ) (u : Fin k → ℝ)
    (g : ∀ i, u i ∈ Icc 0 s) (w : Test (Fin k → Config n)) (c : Continuous w.val)
    (φ : Config n → ℝ) (d : ContDiff ℝ 2 φ) (j : HasCompactSupport φ) :
    (∫ q, (φ (V t q) - φ (V s q) - ∫ r in Ioc s t, generator γ n φ (V r q)) *
        w (fun i => V (u i) q) ∂(Q : Measure (Trajectory n))) = 0 := by
  let μ := (Q : Measure (Trajectory n))
  let Z := w.comp (show Measurable (fun q : Trajectory n => fun i => V (u i) q) from
    Measurable.of_eval fun _ => velocity_meas _)
  have it (r : ℝ) : Integrable (fun q => φ (V r q)) μ := by
    obtain ⟨C,e⟩ := j.exists_bound_of_continuous d.continuous
    exact (integrable_const C).mono' (d.continuous.measurable.comp
      (velocity_meas _)).aestronglyMeasurable (ae_of_all _ fun _ => e _)
  have ig := a.generator_integrable b h lo hi p t d j
  have iz := (Z.comp (measurable_snd (α := ℝ))).mul ig
  have e := a.histories b h lo hi s t p l k u g w c φ d j
  simp_rw [sub_mul (_ - _) _ _]
  erw [integral_sub (Z.mul ((it t).sub' (it s))) (Z.mul ig.integral_prod_right)]
  rw [sub_eq_zero]
  simp_rw [← integral_mul_const]
  exact e.trans (integral_integral_swap
    (f := fun r q => generator γ n φ (V r q) * Z q) iz)

end KacLandau.SDE.Approx
end

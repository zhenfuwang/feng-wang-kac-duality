import KacLandau.UniformStrong
import KacLandau.UniformEntropy
import KacLandau.PairEstimate

/-! # Uniformity on each finite closed time interval -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau

theorem uniform_of_along {A : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {I : Set ℝ} (p : I.Nonempty)
    (h : ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ I) →
      Tendsto (fun n => A n (τ n) - g (τ n)) atTop (𝓝 0)) :
    TendstoUniformlyOn A g atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have w (n : ℕ) : ∃ t ∈ I,
      (dist (g t) (A n t) < ε → ∀ s ∈ I, dist (g s) (A n s) < ε) := by
    by_cases k : ∀ s ∈ I, dist (g s) (A n s) < ε
    · exact ⟨_,p.choose_spec,fun _ => k⟩
    push Not at k
    obtain ⟨t,ht,c⟩ := k
    exact ⟨t,ht,fun ht' => False.elim ((not_lt.mpr c) ht')⟩
  choose τ a b using w
  filter_upwards [Metric.tendsto_nhds.mp (h τ a) ε he] with n hn
  apply b n
  rwa [dist_comm,Real.dist_eq,← sub_zero (A n (τ n) - _),← Real.dist_eq]

theorem uniform_zero_of_along {A : ℕ → ℝ → ℝ} {I : Set ℝ} (p : I.Nonempty)
    (h : ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ I) → Tendsto (fun n => A n (τ n)) atTop (𝓝 0)) :
    TendstoUniformlyOn A (fun _ => 0) atTop I :=
  uniform_of_along p fun τ u => by simpa only [sub_zero] using h τ u

structure UniformChaos (T : ℝ) (F : Ensemble) (f : Curve) : Prop where
  strong : ∀ k : ℕ, 1 ≤ k →
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|) (fun _ => 0) atTop (Icc 0 T)
  wasserstein : ∀ k : ℕ, 1 ≤ k →
    TendstoUniformlyOn (fun n t => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k))
      (fun _ => 0) atTop (Icc 0 T)
  entropy : TendstoUniformlyOn (fun n t => (F n t).entropy / n) (fun t => (f t).entropy)
    atTop (Icc 0 T)
  information : TendstoUniformlyOn (fun n t => (F n t).deviation n (f t).entropy)
    (fun _ => 0) atTop (Icc 0 T)

variable {γ T : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

theorem UniformChaos.test (h : UniformChaos T F f) {k : ℕ} (hk : 1 ≤ k)
    {g : ℕ → ℝ → Config k → ℝ} {C : ℝ} (b : ∀ n t, t ∈ Icc 0 T → ∀ x, |g n t x| ≤ C) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * g n t x)
      (fun _ => 0) atTop (Icc 0 T) := by
  rcases (Icc (0:ℝ) T).eq_empty_or_nonempty with e|p
  · simp [e,Metric.tendstoUniformlyOn_iff]
  refine uniform_zero_of_along p fun τ u => ?_
  have l : Tendsto (fun n => ((F n (τ n)).marginal (f (τ n)) k).dist₁
      ((f (τ n)).tensor k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.strong k hk) ε he] with n hn
    rw [dist_comm]
    exact hn _ (u n)
  have m := l.mul_const C
  rw [zero_mul] at m
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ m
  intro n
  refine abs_integral_le_integral_abs.trans ?_
  rw [PDF.dist₁,← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((((F n (τ n)).marginal (f (τ n)) k).int.sub' ((f (τ n)).tensor k).int).abs.mul_const C) ?_
  exact ae_of_all _ fun x => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (b n _ (u n) x) (abs_nonneg _))

theorem UniformChaos.weak (h : UniformChaos T F f) (k : ℕ) (hk : 1 ≤ k)
    (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * ∏ i, φ (x i))
      (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨B,b⟩ := c.exists_bound_of_continuous d.continuous
  refine h.test hk (C := ∏ _i : Fin k, B) (fun _ _ _ x => ?_)
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
    (Real.norm_eq_abs _).symm.le.trans (b (x i)))

theorem UniformChaos.at_time (h : UniformChaos T F f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Chaos (fun n => F n t) (f t) :=
  ⟨fun k hk φ d c => (h.weak k hk φ d c).tendsto_at ht,
    fun k hk => (h.wasserstein k hk).tendsto_at ht,h.entropy.tendsto_at ht,
    fun k hk => (h.strong k hk).tendsto_at ht⟩

theorem uniform_of_selected {M N : ℝ} (y : Horizon γ T M N f a)
    (sys : Selected γ T M (f 0) F) (d : PairEstimate γ T f a) (p : 0 < T) :
    UniformChaos T F f := by
  have h := y.ref
  have c (τ : ℕ → ℝ) (z : ∀ n, τ n ∈ Icc 0 T) :=
    d.along h.lower h.upper h.toRegular sys τ z
  have v (n) {t} (ht : t ∈ Icc 0 T) :=
    sys n _ ht
  have j (τ : ℕ → ℝ) (z : ∀ n, τ n ∈ Icc 0 T) {k : ℕ} (hk : 1 ≤ k) :=
    array_strong (c τ z) (fun n => (v n (z n)).symm) hk
  have m := Set.nonempty_Icc.mpr p.le
  refine ⟨fun k hk => uniform_zero_of_along m (fun τ z => j τ z hk),
    fun k hk => uniform_zero_of_along m (fun τ z => ?_),
    uniform_of_along m (fun τ z => ?_),uniform_zero_of_along m (fun τ z => ?_)⟩
  · exact array_transport (fun n => y.slice (z n)) (fun n => h.normal _ (z n).1)
      (fun n => (v n (z n)).norm) (j τ z hk)
  · exact array_entropy (fun n => y.slice (z n)) (fun n => h.normal _ (z n).1) (c τ z)
      (fun n => (v n (z n)).norm) (fun n => (v n (z n)).cap)
  exact array_information (fun n => y.slice (z n)) (fun n => h.normal _ (z n).1) (c τ z)
    (fun n => (v n (z n)).norm) (fun n => (v n (z n)).cap)

/-- All four limits hold uniformly on [0,T]. -/
theorem uniform_results (h : Reference γ f a) (sys : MasterFamily γ T (f 0) F)
    (u : FiniteFisher γ (f 0)) (i : HighMoment γ (f 0)) (p : 0 < T) :
    UniformChaos T F f := by
  obtain ⟨M,N,y⟩ := h.horizon i T
  exact uniform_of_selected y (sys.selected h.lower h.upper (h.normal 0 le_rfl) y.one
    (y.cap _ le_rfl)) (h.pair_estimate u i p) p

/-- Even without assuming particle uniqueness there exists an approximating
family of weak solutions with the same conclusions. -/
theorem exists_uniform (h : Reference γ f a)
    (u : FiniteFisher γ (f 0)) (i : HighMoment γ (f 0)) (p : 0 < T) :
    ∃ G : Ensemble, (∀ n, IntegratedWeak (landauMaster γ n) T ((f 0).tensor n) (G n)) ∧
      UniformChaos T G f := by
  obtain ⟨M,N,y⟩ := h.horizon i T
  obtain ⟨G,j,k⟩ := exists_selected h.lower h.upper p (h.normal 0 le_rfl) y.one (y.cap _ le_rfl)
  exact ⟨G,j,uniform_of_selected y k (h.pair_estimate u i p) p⟩

end KacLandau
end

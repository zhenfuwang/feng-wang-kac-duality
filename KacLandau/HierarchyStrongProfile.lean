import KacLandau.HierarchyMeasurable

/-! # Identifying the profile of the collision-walk realization

In addition to the positive levels we need the mean at level zero.
The same centered variance controls both cases. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace KacLandau.Hierarchy
open Duality Cluster Compactness

variable {N k : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {φ : Velocity → ℝ} {B : ℝ} {γ M T : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

def physical (k : ℕ) (B : ℝ) (W : ∀ N, ℝ → Test (Config N)) : Family :=
  fun N t => signed k B (W N t)

theorem physical_bound (k : ℕ) (bp : 0 < B) (W : Test (Config N)) (x : Config N) :
    |signed k B W x| ≤ B^k := by
  unfold signed
  rw [abs_le]
  have a₁ := mul_nonneg (pow_pos bp k).le (W.nonneg x)
  have a₂ := mul_le_of_le_one_right (pow_pos bp k).le (W.le_one x)
  constructor <;> linarith

theorem local_mean (μ : Measure Velocity) [IsProbabilityMeasure μ] (k : ℕ)
    (d : Continuous φ) (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    2 * B^k * (∫ y, localTest k d bp b y ∂law k μ) - B^k = (∫ v, φ v ∂μ)^k := by
  rw [← integral_const_mul]
  have e (y : Config k) : 2 * B^k * localTest k d bp b y = (∏ i, φ (y i)) + B^k :=
    mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0)
  have i : Integrable (fun y : Config k => ∏ j, φ (y j)) (law k μ) := by
    have a := (localTest k d bp b).integrable (law k μ)
    have l : Integrable (fun x => 2 * B^k * localTest k d bp b x - B^k) (law k μ) :=
      (a.const_mul (2 * B^k)).sub (integrable_const (B^k))
    simpa only [e,add_sub_cancel_right] using l
  simp only [e,integral_add i (integrable_const _),integral_const,probReal_univ,
    one_smul,add_sub_cancel_right]
  unfold law iid
  rw [integral_fintype_prod_eq_pow φ,Fintype.card_fin]

theorem level_zero (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (g : Config N → ℝ) (x : Config 0) :
    Scaling.weight N 0 * projected μ g 0 x = ∫ y, g y ∂law N μ := by
  have a (y : Config N) : splice ∅ (Compactness.extend N x) y = y := by
    funext i
    simp [splice]
  simp [Scaling.weight,projected,cumulant,contrast,marginal,a]

theorem profile_bound (μ : Measure Velocity) [IsProbabilityMeasure μ]
    {g : Config N → ℝ} (m : Measurable g) (b : ∀ x, |g x| ≤ B)
    (sy : ∀ (ρ : Perm N) x, g (x ∘ ρ) = g x) (c : ℝ) (n : ℕ) :
    (∫ x, (Scaling.weight N n * projected μ g n x - if n = 0 then c else 0)^2 ∂law n μ) ≤
      ∫ y, (g y - c)^2 ∂law N μ := by
  by_cases p : n = 0
  · subst n
    simp only [level_zero,↓reduceIte,integral_const,probReal_univ,one_smul]
    have j : MemLp g 2 (law N μ) := MemLp.of_bound m.aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b x))
    have l := j.sub (memLp_const c)
    rw [← sq_abs,← Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
    have a := integral_abs_le_sqrt (l.integrable (by norm_num)) l.integrable_sq
    refine le_trans ?_ a
    have y := abs_integral_le_integral_abs (f := fun x => g x - c) (μ := law N μ)
    rw [integral_sub (j.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul] at y
    exact y
  simpa only [p,↓reduceIte,sub_zero] using projected_fluctuation (ν := μ) m b sy
    (Nat.pos_of_ne_zero p) c

def StrongProfile (f : Curve) (T : ℝ) (Φ : Family) (c : ℝ) :=
  ∀ n, TendstoUniformlyOn (fun (N : ℕ) t =>
    ∫ x, (Compactness.scaled f Φ n N t x - traceProfile c n t x)^2 ∂law n (f t).prob)
      (fun _ => 0) atTop (Icc 0 T)

theorem realized_profile (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      (∀ N, Measurable (fun z : ℝ × Config N => W N (min z.1 T) z.2)) ∧
      StrongProfile f T (physical k B W) ((∫ v, φ v ∂(f T).prob)^k) := by
  let u := localTest k d bp b
  let c := ∫ y, u y ∂law k (f T).prob
  have hc : c ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg u.nonneg,?_⟩
    simpa [c] using integral_mono (u.integrable (law k (f T).prob)) (integrable_const (1:ℝ)) u.le_one
  obtain ⟨Z,hz,v⟩ := concentration h sys info moment p (observable k d bp b)
    (observable_symm k d bp b) hc (variance_limit (f T).prob hk d bp b)
  choose W r s eq m using fun N => Version.symmetric_version (hz N).2 h.lower h.upper (hz N).1
  have hw : IsDual γ T (observable k d bp b) W := fun N => ⟨s N,r N⟩
  refine ⟨W,hw,m,fun n => uniform_zero_of_along (Set.nonempty_Icc.mpr p.le) ?_⟩
  intro τ ht
  have l : Tendsto (fun N => ∫ x, (W N (τ N) x - c)^2 ∂law N (f (τ N)).prob) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp v ε he] with N hn
    rw [dist_comm]
    have e : (∫ x, (W N (τ N) x - c)^2 ∂law N (f (τ N)).prob) =
        ∫ x, (Z N (τ N) x - c)^2 ∂law N (f (τ N)).prob := by
      rw [← PDF.prob_tensor]
      refine integral_congr_ae ?_
      filter_upwards [((f (τ N)).tensor N).ac.ae_le (eq N (τ N))] with x hx
      rw [hx]
    rw [e]
    exact hn _ (ht N)
  have L := l.const_mul ((2 * B^k)^2)
  rw [mul_zero] at L
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ L
  intro N
  let U := W N (τ N)
  have m : Measurable (signed k B U) := (measurable_const.mul U.meas).sub measurable_const
  have sy (ρ : Perm N) (x) : signed k B U (x ∘ ρ) = signed k B U x := by
    unfold signed U
    rw [(hw N).1]
  have y := profile_bound (f (τ N)).prob m (physical_bound k bp U) sy
    ((∫ v, φ v ∂(f T).prob)^k) n
  have e (x) : (signed k B U x - (∫ v, φ v ∂(f T).prob)^k)^2 =
      (2 * B^k)^2 * (U x - c)^2 := by
    rw [← local_mean (f T).prob k d bp b]
    unfold signed c u
    ring
  simp only [e,integral_const_mul] at y
  exact y

end KacLandau.Hierarchy
end

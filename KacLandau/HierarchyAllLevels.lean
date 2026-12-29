import KacLandau.HierarchyConvergence

/-! # An independent estimate on the whole sequence of positive levels

For the collision-walk dual, the fluctuation estimate is uniform in
the choice of the level. This gives a separate check of the conclusion
of the hierarchy argument, including levels growing with N. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau
open Hierarchy.Compactness Cluster Duality

theorem Hierarchy.Compactness.projected_fluctuation {N n : ℕ}
    {ν : Measure Velocity} [IsProbabilityMeasure ν] {Φ : Config N → ℝ} {B : ℝ}
    (m : Measurable Φ) (b : ∀ x, |Φ x| ≤ B) (sy : ∀ (σ : Perm N) x, Φ (x ∘ σ) = Φ x)
    (p : 0 < n) (c : ℝ) :
    (∫ x, (Hierarchy.Scaling.weight N n * projected ν Φ n x)^2 ∂law n ν) ≤
      ∫ x, (Φ x - c)^2 ∂law N ν := by
  by_cases q : n ≤ N
  · let s := Finset.univ.image (Fin.castLE q)
    have card : s.card = n := by simp [s, Finset.card_image_of_injective _ (Fin.castLE_injective q)]
    have h := level_fluctuation ν m b sy (s := s)
      (Finset.card_pos.mp (card.trans_gt p)) c
    have j := (projected_control (ν := ν) m b sy n).1
    rw [← int_mp (mp_block ν (Fin.castLE_injective q)) (j.pow_const 2)]
    rw [card] at h
    simp only [projected_comp _ q, mul_pow, integral_const_mul, Hierarchy.Scaling.weight,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h
  simp only [projected,q,↓reduceDIte,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,integral_zero]
  exact integral_nonneg fun _ => sq_nonneg _

/-- In particular any choice of one positive level per system size
has a vanishing rescaled L² norm, uniformly in time. -/
theorem Article.all_positive_levels {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    {k : ℕ} (hk : 0 < k) {φ : Velocity → ℝ} (d : Continuous φ)
    {B : ℝ} (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
    ∀ r : ℕ → ℕ, (∀ N, 0 < r N) →
      TendstoUniformlyOn (fun (N : ℕ) t =>
        ∫ x, (Hierarchy.Compactness.scaled f (fun j s => signed k B (W j s)) (r N) N t x)^2 ∂law (r N) (f t).prob)
        (fun _ => 0) atTop (Icc 0 T) := by
  let u := localTest k d bp b
  let c := ∫ y, u y ∂law k (f T).prob
  have hc : c ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg u.nonneg, ?_⟩
    simpa [c] using integral_mono (u.integrable (law k (f T).prob)) (integrable_const (1:ℝ)) u.le_one
  obtain ⟨W,hw,v⟩ := concentration h sys info moment p (observable k d bp b)
    (observable_symm k d bp b) hc (variance_limit (f T).prob hk d bp b)
  refine ⟨W,hw,fun r pr => uniform_zero_of_along (Set.nonempty_Icc.mpr p.le) ?_⟩
  intro τ ht
  have l : Tendsto (fun N => ∫ x, (W N (τ N) x - c)^2 ∂law N (f (τ N)).prob) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp v ε he] with N hn
    rw [dist_comm]
    exact hn _ (ht N)
  have L := l.const_mul ((2 * B^k)^2)
  rw [mul_zero] at L
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ L
  intro N
  let U := W N (τ N)
  have m : Measurable (signed k B U) := (measurable_const.mul U.meas).sub measurable_const
  have bd (x) : |signed k B U x| ≤ B^k := by
    unfold signed
    rw [abs_le]
    have a₁ := mul_nonneg (pow_pos bp k).le (U.nonneg x)
    have a₂ := mul_le_of_le_one_right (pow_pos bp k).le (U.le_one x)
    constructor <;> linarith
  have sy (σ : Perm N) (x) : signed k B U (x ∘ σ) = signed k B U x := by
    unfold signed U
    rw [(hw N).1]
  have y := projected_fluctuation (ν := (f (τ N)).prob) m bd sy (pr N) (2 * B^k * c - B^k)
  have e (x) : (signed k B U x - (2 * B^k * c - B^k))^2 =
      (2 * B^k)^2 * (U x - c)^2 := by unfold signed; ring
  simp only [e, integral_const_mul] at y
  exact y

end KacLandau
end

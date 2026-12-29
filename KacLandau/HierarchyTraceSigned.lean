import KacLandau.HierarchyTraceLimit

/-!
# Passing the terminal term for the signed backward observable

The collision semigroup acts on tests with values in [0,1]. On positive
levels its affine normalization reduces to multiplication by 2 B^k.
This allows the scalar time trace to be obtained for the test actually
used to construct the dual.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Cluster Duality Scaling

variable {γ T B : ℝ} {f : Curve} {d : ScalarField} {k n N : ℕ}
  {φ : Velocity → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → ℕ}

theorem signed_cumulant (P : PDF Velocity) (w : Test (Config N))
    {s : Labels N} (hs : s.Nonempty) (B : ℝ) (k : ℕ) (x : Config N) :
    cumulant P.prob (signed k B w) s x = 2 * B^k * cumulant P.prob w.val s x := by
  have v (y : Config N) : |2 * B^k * w y| ≤ |2 * B^k| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans (w.norm_le y))
  unfold signed
  rw [shift (Φ := fun y => 2 * B^k * w y) _ (measurable_const.mul w.meas) v hs]
  simp only [cumulant,contrast,marginal,integral_const_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [l.NeBot] in
theorem signed_end_limit (growth : Tendsto K l atTop) (pn : 0 < n)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B) (k : ℕ)
    (g : ∀ j, Factors (K j)) (W : ∀ j, ℝ → Test (Config (K j)))
    (r : ∀ j, Represents γ T (observable k c bp bd (K j)) (W j))
    (s : ∀ j, Labels (K j)) (hs : ∀ᶠ j in l, (s j).card = n) (f : Curve) :
    Tendsto (fun j => Scaling.weight (K j) n *
      (2 * B^k * testedCumulant (g j) (W j) f (s j) T)) l (𝓝 0) := by
  have test : Integrable φ (f T).prob := (integrable_const B).mono' c.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (bd x))
  have v : TendstoUniformly (terminalScaled (f T).prob k φ n) (fun _ => 0) atTop := by
    simpa only [finalData,pn.ne',↓reduceIte] using lemma_4_4 test bd k n
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [growth.eventually (eventually_ge_atTop k),hs,
    growth.eventually (Metric.tendstoUniformly_iff.mp v _ (half_pos he))]
      with j hj sj lj
  have ne := Finset.card_pos.mp (sj.trans_gt pn)
  rw [finite_end f (r j),← integral_const_mul,← integral_const_mul,dist_zero_right]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun x => ?_)).trans_lt ?_
  · rw [← signed_cumulant _ _ ne,funext (signed_terminal hj c bp bd),end_point _ _ sj test hj]
    simpa only [dist_zero_left] using (lj (fun i => x ((Finset.equivFinOfCardEq sj).symm i))).le
  rw [probReal_univ,mul_one]
  exact half_lt_self he

/-- Scalar convergence data for a product test of a positive level.
Only finite equations and integrated contractions enter. The split
is that of the unscaled positive dual before undoing its normalization. -/
def SignedTests (γ T : ℝ) (f : Curve) (d : ScalarField)
    (K : ι → ℕ) (l : Filter ι) (W : ∀ j, ℝ → Test (Config (K j)))
    (B : ℝ) (k n : ℕ) (y z : ℝ → ℝ) : Prop :=
  ∃ (g : ∀ j, Factors (K j)) (s : ∀ j, Labels (K j)) (u : ι → ℝ → Term → ℝ),
    (∀ j i, Profile (g j i).val) ∧ (∀ᶠ j in l, (s j).card = n) ∧
    (∀ a ∈ Ioo 0 T, ∀ᶠ j in l, ∀ t ∈ Ioo a T,
      Contractions γ (g j) (W j) f d (s j) t (u j t)) ∧
    (∀ a ∈ Ioo 0 T, ∀ᶠ j in l, ∀ i, IntervalIntegrable (fun t => u j t i) volume a T) ∧
    (∀ a ∈ Ioo 0 T, Tendsto (fun j => Scaling.weight (K j) n *
      ∫ t in a..T, 2 * B^k * testedCumulant (g j) (W j) f (s j) t)
      l (𝓝 (∫ t in a..T, y t))) ∧
    (∀ a ∈ Ioo 0 T, ∃ v : Term → ℝ, (∀ i, Tendsto
      (fun j => rescale n (K j) (ramp a T (fun t i => 2 * B^k * u j t i)) i)
        l (𝓝 (v i))) ∧ limiting n v = ∫ t in a..T, (t-a)*z t)

theorem SignedTests.ramps (growth : Tendsto K l atTop) (pn : 0 < n)
    (h : Regular f d) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    {W : ∀ j, ℝ → Test (Config (K j))}
    (r : ∀ j, Represents γ T (observable k c bp bd (K j)) (W j))
    {y z : ℝ → ℝ} (tests : SignedTests γ T f d K l W B k n y z) :
    Ramps T y z 0 := by
  obtain ⟨g,s,u,p,hs,split,int,cx,con⟩ := tests
  have e := signed_end_limit growth pn c bp bd k g W r s hs f
  refine ramp_limit growth n
    (Y := fun j t => 2 * B^k * testedCumulant (g j) (W j) f (s j) t)
    (fun j t i => 2 * B^k * u j t i) e
    (fun _ ha => .of_forall fun j =>
      continuousOn_const.mul (finite_cont h lo hi (r j) _ _ ha.1)) ?_ ?_ cx con
  · intro a ha
    filter_upwards [growth.eventually (eventually_ge_atTop 1),hs,split a ha] with j hj sj dj t ht
    have dt := dj t ht
    unfold Contractions at dt
    have m : tested n (K j) (fun i => 2 * B^k * u j t i) = 2 * B^k * tested n (K j) (u j t) := by
      rw [tested,tested,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [m,← sj,dt.tested_eq]
    exact ((finite_hierarchy hj (p j) h lo hi (r j) ⟨ha.1.trans ht.1,ht.2⟩ (s j)).2).const_mul _
  intro a ha
  filter_upwards [int a ha] with j hj i
  exact (hj i).const_mul _

end KacLandau.Hierarchy.Trace
end

import KacLandau.Cluster
import KacLandau.BackwardVariance
import KacLandau.TerminalVariance

/-!
# The first two backward correlations

In the collision-walk realization of the dual, the terminal U-statistic
concentrates under the product law. Propagation of that concentration and
the binomial factors in Lemma 2.4 give uniform decay of the spatial L²
norms. No hierarchy compactness theorem is needed for this argument.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
namespace KacLandau

namespace Duality

/-- Undo the affine normalization used by the positive walk. -/
def signed {n : ℕ} (k : ℕ) (B : ℝ) (w : Test (Config n)) (x : Config n) :=
  2 * B^k * w x - B^k

theorem signed_terminal {n k : ℕ} {φ : Velocity → ℝ} {B : ℝ} (hn : k ≤ n)
    (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B) (x : Config n) :
    signed k B (observable k d p b n) x = terminal k φ x := by
  simp only [signed, observable, dite_eq_left hn, terminalTest]
  rw [mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0),add_sub_cancel_right]

/-- The j-coordinate cumulant, extended by zero for n < j. -/
def correlation (j : ℕ) [Nonempty (Fin j)] {n : ℕ} (μ : Measure Velocity)
    (g : Config n → ℝ) : Config j → ℝ :=
  if h : j ≤ n then Cluster.restricted μ g (Fin.castLE h) else fun _ => 0

variable {n : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]

theorem correlation_bounds {g : Config n → ℝ} {B : ℝ} (m : Measurable g)
    (b : ∀ x, |g x| ≤ B) (sym : ∀ (σ : Perm n) x, g (x ∘ σ) = g x) (c : ℝ) :
    (∫ x, correlation 1 μ g x ^ 2 ∂law 1 μ) ≤ (∫ x, (g x - c)^2 ∂law n μ) ∧
    (∫ x, ((n:ℝ) * correlation 2 μ g x) ^ 2 ∂law 2 μ) ≤
      4 * ∫ x, (g x - c)^2 ∂law n μ := by
  have pos : 0 ≤ ∫ x, (g x - c)^2 ∂law n μ := integral_nonneg fun _ => sq_nonneg _
  have card {j : ℕ} (h : j ≤ n) :
      (Finset.univ.image (Fin.castLE h)).card = j := by
    rw [card_image_of_injective _ (Fin.castLE_injective h), card_univ, Fintype.card_fin]
  constructor
  · by_cases h : 1 ≤ n
    · simp only [correlation, dite_eq_left h, Cluster.restrict_norm μ m (Fin.castLE_injective h)]
      exact Cluster.rescaled_one μ m b sym (card h) c
    simpa [correlation,h] using pos
  by_cases h : 2 ≤ n
  · simp only [correlation, dite_eq_left h, mul_pow, integral_const_mul,
      Cluster.restrict_norm μ m (Fin.castLE_injective h)]
    exact Cluster.rescaled_two μ m b sym (card h) c
  simpa [correlation,h] using mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) pos

end Duality
open Duality

/-- Strong spatial L² version of the two limits in Proposition 2.3 for
the symmetric weak limits of the collision walk. W is the [0,1]-valued
normalization, and the correlations use the original signed scale. -/
theorem Article.proposition_2_3 {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    {k : ℕ} (hk : 0 < k) {φ : Velocity → ℝ} (d : Continuous φ)
    {B : ℝ} (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ W : ∀ n, ℝ → Test (Config n), IsDual γ T (observable k d bp b) W ∧
      TendstoUniformlyOn (fun (n : ℕ) t =>
        ∫ x, correlation 1 (f t).prob (signed k B (W n t)) x ^ 2 ∂law 1 (f t).prob)
        (fun _ => 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun (n : ℕ) t =>
        ∫ x, ((n:ℝ) * correlation 2 (f t).prob (signed k B (W n t)) x) ^ 2 ∂law 2 (f t).prob)
        (fun _ => 0) atTop (Icc 0 T) := by
  let u := localTest k d bp b
  let c := ∫ y, u y ∂law k (f T).prob
  have hc : c ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg u.nonneg, ?_⟩
    simpa [c] using integral_mono (u.integrable (law k (f T).prob)) (integrable_const (1:ℝ)) u.le_one
  obtain ⟨W,hw,v⟩ := concentration h sys info moment p (observable k d bp b)
    (observable_symm k d bp b) hc (variance_limit (f T).prob hk d bp b)
  let D (n : ℕ) (t : ℝ) := ∫ x, (W n t x - c)^2 ∂law n (f t).prob
  have dv (τ : ℕ → ℝ) (ht : ∀ n, τ n ∈ Icc 0 T) :
      Tendsto (fun n => D n (τ n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp v ε he] with n hn
    rw [dist_comm]
    exact hn _ (ht n)
  have est (n : ℕ) (t : ℝ) :
      (∫ x, correlation 1 (f t).prob (signed k B (W n t)) x ^ 2 ∂law 1 (f t).prob) ≤
        (2 * B^k)^2 * D n t ∧
      (∫ x, ((n:ℝ) * correlation 2 (f t).prob (signed k B (W n t)) x) ^ 2 ∂law 2 (f t).prob) ≤
        4 * ((2 * B^k)^2 * D n t) := by
    have m : Measurable (signed k B (W n t)) :=
      (measurable_const.mul (W n t).meas).sub measurable_const
    have bd (x) : |signed k B (W n t) x| ≤ B^k := by
      unfold signed
      rw [abs_le]
      have l := mul_nonneg (pow_pos bp k).le ((W n t).nonneg x)
      have r := mul_le_of_le_one_right (pow_pos bp k).le ((W n t).le_one x)
      constructor <;> linarith
    have sy (σ : Perm n) (x) : signed k B (W n t) (x ∘ σ) = signed k B (W n t) x := by
      unfold signed
      rw [(hw n).1 t]
    have r := correlation_bounds (μ := (f t).prob) m bd sy (2 * B^k * c - B^k)
    have e (x) : (signed k B (W n t) x - (2 * B^k * c - B^k))^2 =
        (2 * B^k)^2 * (W n t x - c)^2 := by unfold signed; ring
    simp only [e, integral_const_mul] at r
    exact r
  refine ⟨W,hw,uniform_zero_of_along (Set.nonempty_Icc.mpr p.le) ?_,
    uniform_zero_of_along (Set.nonempty_Icc.mpr p.le) ?_⟩
  · intro τ ht
    have l := (dv τ ht).const_mul ((2 * B^k)^2)
    rw [mul_zero] at l
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (est n (τ n)).1) l
  intro τ ht
  have l := ((dv τ ht).const_mul ((2 * B^k)^2)).const_mul 4
  rw [mul_zero, mul_zero] at l
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => (est n (τ n)).2) l

end KacLandau
end

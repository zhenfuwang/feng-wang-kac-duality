import KacLandau.Correlations
import KacLandau.WeakStar

/-! # Testing the first two signed correlations in space and time -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
open Duality

theorem Duality.correlation_mem (j : ℕ) [Nonempty (Fin j)] {n : ℕ} (hj : j ≤ n)
    (μ : Measure Velocity) [IsProbabilityMeasure μ] (k : ℕ) {B : ℝ} (bp : 0 < B)
    (w : Test (Config n)) :
    MemLp (correlation j μ (signed k B w)) 2 (law j μ) := by
  have m : Measurable (signed k B w) := (measurable_const.mul w.meas).sub measurable_const
  have bd (x) : |signed k B w x| ≤ B^k := by
    unfold signed
    rw [abs_le]
    have l := mul_nonneg (pow_pos bp k).le (w.nonneg x)
    have r := mul_le_of_le_one_right (pow_pos bp k).le (w.le_one x)
    constructor <;> linarith
  rw [correlation, dite_eq_left hj]
  refine MemLp.of_bound (Cluster.restricted_meas μ m _).aestronglyMeasurable
    ((Finset.univ.image (Fin.castLE hj)).powerset.card * B^k) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Cluster.cumulant_bound μ m bd _ _

/-- Proposition 2.3 in duality with L¹ in time and L² in space.
The definition of WeakStarZero specifies the measurability of the scalar
pairings required to form the time integrals. -/
theorem Article.proposition_2_3_weak_star {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    {k : ℕ} (hk : 0 < k) {φ : Velocity → ℝ} (d : Continuous φ)
    {B : ℝ} (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ W : ∀ n, ℝ → Test (Config n), IsDual γ T (observable k d bp b) W ∧
      WeakStarZero T (fun t => law 1 (f t).prob)
        (fun n t => correlation 1 (f t).prob (signed k B (W n t))) ∧
      WeakStarZero T (fun t => law 2 (f t).prob)
        (fun n t x => (n:ℝ) * correlation 2 (f t).prob (signed k B (W n t)) x) := by
  obtain ⟨W,y,r,s⟩ := Article.proposition_2_3 h sys info moment p hk d bp b
  refine ⟨W,y,weak_star_of_uniform_sq ?_ r,weak_star_of_uniform_sq ?_ s⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ae_of_all _ fun t => correlation_mem 1 hn (f t).prob k bp (W n t)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ae_of_all _ fun t => (correlation_mem 2 hn (f t).prob k bp (W n t)).const_mul _

end KacLandau
end

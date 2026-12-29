import KacLandau.SDEApproxDistribution

/-!
# The integrated martingale identities on path space

The canonical coordinate process is tested against continuous functions
of its entire past. An L¹ approximation argument allows a singular,
possibly discontinuous, Itô generator at the current time.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M s t T : ℝ} {φ ψ : Config n → ℝ}
  {v : Test (Trajectory n)}

theorem correlation_diff (a : Scheme.Start (P.tensor n) M) (γ : ℝ)
    (w : ℕ → Test (Sample n)) (t : ℝ) (i : Integrable φ) (j : Integrable ψ) :
    |correlation P γ w φ t - correlation P γ w ψ t| ≤ M * lOne (φ - ψ) :=
  le_of_tendsto' ((moment_limit a γ i w (le_refl t)).sub
    (moment_limit a γ j w (le_refl t))).abs fun m => moment_diff a γ t w m _ i j

theorem path_diff {μ : Measure (Trajectory n)} {D : PDF (Config n)}
    (a : Scheme.Start D M) (l : MeasurePreserving (eval t) μ D.prob)
    (v : Test (Trajectory n)) (i : Integrable φ) (j : Integrable ψ) :
    |(∫ r, φ (eval t r) * v r ∂μ) - ∫ r, ψ (eval t r) * v r ∂μ| ≤ M * lOne (φ - ψ) := by
  have b := l.integrable_comp_of_integrable (a.expect_int i)
  have c := l.integrable_comp_of_integrable (a.expect_int j)
  have d := (i.sub j).abs
  have f := a.expect_int d
  have e : (∫ r, |(φ - ψ) (eval t r)| ∂μ) ≤ M * lOne (φ - ψ) := by
    rw [mp_int l f,a.expect]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((pair_le d a.test).trans ?_))
      a.pos.le
    simp [lOne]
  have y := v.mul b
  have z := v.mul c
  simp only [Function.comp_apply] at y z
  rw [← integral_sub y z]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ e)
  refine integral_mono (y.sub' z).abs (l.integrable_comp_of_integrable f) (fun r => ?_)
  change |φ _ * v r - ψ _ * v r| ≤ |φ _ - ψ _|
  rw [← sub_mul,abs_mul,abs_of_nonneg (v.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (v.le_one _)

theorem PathSolution.correlation_eq (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (cv : Continuous v.val) (t : ℝ)
    (i : Integrable φ) :
    correlation P γ (pastTest γ v) φ t =
      ∫ r, φ (eval t r) * v r ∂(Q : Measure (Trajectory n)) := by
  obtain ⟨y⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (pdf_tensor_cap h n)
  have p : 0 < M^n := pow_pos b _
  obtain ⟨z⟩ := Scheme.Start.exists_of_cap p (ae_of_all _ (a.cap t))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨g,k,d,u⟩ := lOne_approx i (show 0 < ε/2/M^n by positivity)
  have j : Integrable g := d.continuous.integrable_of_hasCompactSupport k
  have r := (le_div_iff₀' p).mp u
  refine (abs_sub_le _ (correlation P γ (pastTest γ v) g t) _).trans ?_
  rw [zero_add,← add_halves ε]
  refine add_le_add ((correlation_diff y γ _ t i j).trans r) ?_
  rw [a.continuous_correlation cv t d.continuous k,abs_sub_comm]
  exact (path_diff z (a.law t) v i j).trans r

/-- Integrated martingale problem against continuous history tests.
The time integral is taken after integrating over paths. -/
def MartingaleIdentities (γ : ℝ) (μ : Measure (Trajectory n)) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → s ≤ t → ∀ v : Test (Trajectory n),
    Continuous v.val → Before s v → ∀ φ : Config n → ℝ,
      ContDiff ℝ 2 φ → HasCompactSupport φ →
      ContinuousOn (fun u => ∫ r, generator γ n φ (eval u r) * v r ∂μ) (Ici s) ∧
      (∫ r, (φ (eval t r) - φ (eval s r)) * v r ∂μ) =
        ∫ u in Ioc s t, ∫ r, generator γ n φ (eval u r) * v r ∂μ

theorem PathSolution.martingale (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    MartingaleIdentities γ (Q : Measure (Trajectory n)) := by
  intro s t p l w c r f d k
  have i : Integrable f := d.continuous.integrable_of_hasCompactSupport k
  have j := generator_int lo hi d k
  have past := pull_past γ r
  obtain ⟨y⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (pdf_tensor_cap h n)
  have z (u) : Integrable (fun r => f (eval u r) * w r) (Q : Measure (Trajectory n)) := by
    obtain ⟨e⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    exact w.mul ((a.law u).integrable_comp_of_integrable (e.expect_int i))
  have g := correlation_cont y lo hi past p j
  have q := correlation_martingale b h lo hi past p l d k
  rw [show correlation P γ (pastTest γ w) (generator γ n f) =
      fun u => ∫ r, generator γ n f (eval u r) * w r ∂(Q : Measure (Trajectory n))
      from funext fun u => a.correlation_eq b h c u j] at g q
  refine ⟨g,?_⟩
  simp_rw [sub_mul]
  rw [integral_sub (z t) (z s),← a.correlation_eq b h c t i,
    ← a.correlation_eq b h c s i]
  exact q

/-- A joint process for general iid bounded initial data. The topology
used to obtain the probability measure is that of pointwise convergence.
A continuous modification and a stochastic-integral representation are
separate requirements for an Itô solution. -/
theorem exists_martingale_law (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ v, P v ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n)),
      PathSolution γ T M P Q F ∧
      HasLaw (eval 0) (law n P.prob) (Q : Measure (Trajectory n)) ∧
      MartingaleIdentities γ (Q : Measure (Trajectory n)) := by
  obtain ⟨Q,F,a⟩ := exists_path_solution lo hi p b h n
  rw [← PDF.prob_tensor,← a.equation.initial]
  exact ⟨Q,F,a,(a.law 0).hasLaw,a.martingale b h lo hi⟩

end KacLandau.SDE.Approx
end

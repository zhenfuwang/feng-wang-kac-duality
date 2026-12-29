import KacLandau.SDEDriverHilbert

/-!
# Isometric stochastic integral for the continuous particle solution

The compensated tests are square integrable. Their pairwise products minus
the integrated channel covariances are martingales. The residual projection
records directions that cannot be recovered from the observed martingales.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE

open Approx MartingaleSystem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}

structure IntegralDecomposition (A : MartingaleSystem γ X m μ) where
  integral : NoiseSpace n μ →L[ℝ] Lp ℝ 2 μ
  residual : NoiseSpace n μ →L[ℝ] NoiseSpace n μ
  elementary : ∀ a, integral (A.source a) = A.target a ∧ residual (A.source a) = 0
  covariance : ∀ x y, ⟪integral x, integral y⟫ + ⟪residual x, residual y⟫ = ⟪x,y⟫
  project : ∀ x, residual (residual x) = residual x
  vanish : ∀ x, integral (residual x) = 0
  graph : ∀ x, (x-residual x,integral x) ∈ (Submodule.span ℝ
    (range (fun a => (A.source a,A.target a)))).topologicalClosure

theorem MartingaleSystem.exists_decomposition (A : MartingaleSystem γ X m μ) :
    Nonempty (IntegralDecomposition A) := by
  obtain ⟨I,D,e,c,p,v,g⟩ := Driver.split_isometry A.gram
  exact ⟨I,D,e,c,p,v,g⟩

namespace IntegralDecomposition
variable {A : MartingaleSystem γ X m μ} (L : IntegralDecomposition A)

theorem contraction (x : NoiseSpace n μ) : ‖L.integral x‖ ≤ ‖x‖ := by
  have e := L.covariance x x
  simp only [real_inner_self_eq_norm_sq] at e
  nlinarith [sq_nonneg ‖L.residual x‖,norm_nonneg (L.integral x),norm_nonneg x]

theorem represents (a : Elementary n (Filtration.natural X m)) :
    (L.integral (A.source a) : Ω → ℝ) =ᵐ[μ] a.gain γ X := by
  rw [(L.elementary a).1]
  exact (A.gain_mem a).coeFn_toLp

end IntegralDecomposition

namespace Approx
variable {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {M T : ℝ}

private theorem bounded_law_drift (a : PathSolution γ T M P Q F)
    (b : 0 < M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {X : ℝ≥0 → Trajectory n → Config n} (m : ∀ t, StronglyMeasurable (X t))
    (c : ∀ q, Continuous (fun t => X t q))
    (l : ∀ t : ℝ≥0, HasLaw (X t) (F t).prob (Q : Measure (Trajectory n)))
    {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (j : HasCompactSupport φ) (t : ℝ≥0) :
    Integrable (fun r : ℝ × Trajectory n => along X (generator γ n φ) r.2 r.1)
      ((volume.restrict (Ioc 0 (t:ℝ))).prod (Q : Measure (Trajectory n))) := by
  let μ := (Q : Measure (Trajectory n))
  have z := measurable_uncurry_of_continuous_of_measurable
    (u := fun u : ℝ => X u.toNNReal)
    (fun q => (c q).comp continuous_real_toNNReal) (fun u => (m _).measurable)
  have e := (generator_meas (γ := γ) d).comp z
  have i := generator_int lo hi d j
  have y (u : ℝ) : MeasurePreserving (X u.toNNReal) μ (F u.toNNReal).prob :=
    ⟨(m _).measurable,(l _).map_eq⟩
  refine (integrable_prod_iff e.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun u => ?_
    obtain ⟨g⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u.toNNReal))
    exact (y u).integrable_comp_of_integrable (g.expect_int i)
  · refine (integrable_const (M^n * lOne (generator γ n φ))).mono'
      e.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun u => ?_)
    obtain ⟨g⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u.toNNReal))
    change ‖∫ q, ‖generator γ n φ (X u.toNNReal q)‖ ∂μ‖ ≤ _
    simp_rw [Real.norm_eq_abs]
    rw [mp_int (y u) (g.expect_int i.abs),g.expect,abs_mul,abs_of_pos g.pos]
    refine mul_le_mul_of_nonneg_left ((pair_le i.abs g.test).trans ?_) g.pos.le
    simp [lOne]

theorem exists_isometric_process (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n))
      (X : ℝ≥0 → Trajectory n → Config n) (m : ∀ t, StronglyMeasurable (X t))
      (A : MartingaleSystem γ X m (Q : Measure (Trajectory n))),
      PathSolution γ T M P Q F ∧
      HasLaw (X 0) (law n P.prob) (Q : Measure (Trajectory n)) ∧
      (∀ t : ℝ≥0, HasLaw (X t) (F t).prob (Q : Measure (Trajectory n))) ∧
      (∀ q t, totals (X t q) = totals (X 0 q)) ∧
      (∀ (f : Config n → ℝ), ContDiff ℝ 2 f → HasCompactSupport f → ∀ c t,
        MemLp (integrand γ f c ∘ X t) 2 (Q : Measure (Trajectory n))) ∧
      (∀ f g : Config n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        ContDiff ℝ 2 g → HasCompactSupport g →
        Martingale (productProcess γ X f g) (Filtration.natural X m)
          (Q : Measure (Trajectory n))) ∧ Nonempty (IntegralDecomposition A) := by
  obtain ⟨Q,F,X,m,a,y,l,c,r⟩ := exists_martingale_process lo hi p b h n
  have A : MartingaleSystem γ X m (Q : Measure (Trajectory n)) :=
    ⟨fun q => (c q).1,bounded_law_drift a b lo hi m (fun q => (c q).1) l,
      fun d j => r _ d j⟩
  refine ⟨Q,F,X,m,A,a,y,l,fun q => (c q).2,?_,
    fun _ _ d j e k => A.product_martingale d j e k,A.exists_decomposition⟩
  intro f d j v t
  obtain ⟨g⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap t))
  have z : MeasurePreserving (X t) (Q : Measure (Trajectory n)) (F t).prob :=
    ⟨(m _).measurable,(l _).map_eq⟩
  refine (memLp_two_iff_integrable_sq
    ((integrand_measurable γ d v).comp (m t).measurable).aestronglyMeasurable).mpr ?_
  exact coefficient_sq_of_bracket (m t).measurable d
    (bracket_integrable_of_generator (m t).measurable (fun e k =>
      z.integrable_comp_of_integrable (g.expect_int (generator_int lo hi e k))) d j d j) v

end Approx
end KacLandau.SDE
end

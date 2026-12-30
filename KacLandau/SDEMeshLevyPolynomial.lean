import KacLandau.SDEMeshLevyTaylor
import KacLandau.SDEMeshLevyWeight

/-! # Conditional quadratic approximation of one characteristic function increment -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


variable {G : Ω → ℂ} {D : Ω → ℝ} {v : ℝ}

theorem polynomial_integral (d : MemLp D 2 μ) (p : Moment μ ℱ s D 0)
    (w : Moment μ ℱ s (D^2) v) (a : StronglyMeasurable[ℱ s] G) (b : ∀ q, ‖G q‖ ≤ 1) :
    Integrable (fun q => G q * polynomial (D q)) μ ∧
    (∫ q, G q * polynomial (D q) ∂μ) = ((1-v/2 : ℝ) : ℂ) * ∫ q, G q ∂μ := by
  have h := (a.mono (ℱ.le s)).aestronglyMeasurable (μ := μ)
  have i := d.integrable (by norm_num)
  have j : Integrable (D^2) μ := (memLp_two_iff_integrable_sq d.1).mp d
  have r := i.smul_bdd 1 h (ae_of_all _ b)
  have k := j.smul_bdd 1 h (ae_of_all _ b)
  have e := weighted i p a r
  have f := weighted j w a k
  have g := (integrable_const (1:ℝ)).mono' h (ae_of_all _ b)
  have eq : (fun q => G q * polynomial (D q)) =
      (fun q => G q + (D q • G q) * Complex.I - ((D^2) q • G q) * (1/2:ℂ)) := by
    funext q
    simp only [polynomial,Complex.real_smul,Pi.pow_apply,Complex.ofReal_pow]
    ring
  have l : Integrable (fun q => (D q • G q) * Complex.I) μ := r.mul_const _
  have u : Integrable (fun q => ((D^2) q • G q) * (1/2:ℂ)) μ := k.mul_const _
  have o : Integrable (fun q => G q + (D q • G q) * Complex.I) μ := g.add l
  rw [eq]
  refine ⟨o.sub u,?_⟩
  rw [integral_sub o u,integral_add g l,integral_mul_const,integral_mul_const,e,f,
    zero_smul,Complex.real_smul]
  push_cast
  ring

theorem phase_estimate (d : MemLp D 2 μ) (p : Moment μ ℱ s D 0)
    (w : Moment μ ℱ s (D^2) v) (a : StronglyMeasurable[ℱ s] G) (b : ∀ q, ‖G q‖ ≤ 1)
    {R : Ω → ℝ} (i : Integrable R μ) (z : ∀ q, ‖phase (D q) - polynomial (D q)‖ ≤ R q) :
    ‖(∫ q, G q * phase (D q) ∂μ) - ((1-v/2 : ℝ) : ℂ) * ∫ q, G q ∂μ‖ ≤ ∫ q, R q ∂μ := by
  obtain ⟨j,e⟩ := polynomial_integral d p w a b
  have y : Continuous phase := by unfold phase; fun_prop
  have k : Integrable (fun q => G q * phase (D q)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((a.mono (ℱ.le s)).aestronglyMeasurable.mul (y.comp_aestronglyMeasurable d.1))
      (ae_of_all _ fun q => ?_)
    rw [norm_mul,phase_norm,mul_one]
    exact b q
  rw [← e,← integral_sub k j]
  refine norm_integral_le_of_norm_le i (ae_of_all _ fun q => ?_)
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (b q)).trans (z q)

end KacLandau.SDE.Driver.Levy
end

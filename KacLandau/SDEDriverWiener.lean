import KacLandau.SDEDriver
import KacLandau.SDEInitial

/-! # Independent Wiener integral on the enlarged sample space -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}

structure Pulse (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  t : ℝ≥0
  B : Set Ω
  meas : MeasurableSet B
  c : Channel n

abbrev unitDir {n : ℕ} (c : Channel n) : EuclideanSpace ℝ (Channel n) :=
  EuclideanSpace.single c 1

namespace Pulse
variable (μ) (a b : Pulse n Ω)

def cell := Ioc (0:ℝ) a.t ×ˢ a.B
theorem cell_meas : MeasurableSet a.cell := measurableSet_Ioc.prod a.meas
def vector := a.cell.indicator (fun _ => unitDir a.c)
def sample := (Prod.fst ⁻¹' a.B).indicator (W a.c a.t (X := Ω))

theorem vector_mem : MemLp a.vector 2 ((volume : Measure ℝ).prod μ) := by
  rw [vector,memLp_indicator_iff_restrict a.cell_meas,cell,← Measure.prod_restrict]
  exact memLp_const _

theorem sample_mem : MemLp a.sample 2 (source n μ) :=
  ((source_brownian μ a.c).isGaussianProcess.hasGaussianLaw_eval a.t).memLp_two.indicator
    (measurable_fst a.meas)

def H : NoiseSpace n μ := (a.vector_mem μ).toLp _
def K : Lp ℝ 2 (source n μ) := (a.sample_mem μ).toLp _

theorem gram_vector : ⟪a.H μ,b.H μ⟫ =
    μ.real (a.B ∩ b.B) * (min (a.t:ℝ) (b.t:ℝ) * ⟪unitDir a.c,unitDir b.c⟫) := by
  rw [L2.inner_def]
  let F (_ : ℝ × Ω) := ⟪unitDir a.c,unitDir b.c⟫
  refine Eq.trans (b := ∫ q, (a.cell ∩ b.cell).indicator F q
    ∂((volume : Measure ℝ).prod μ)) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [(a.vector_mem μ).coeFn_toLp,(b.vector_mem μ).coeFn_toLp] with q ea eb
    rw [H,H,ea,eb,vector,vector]
    by_cases i : q ∈ a.cell <;> by_cases j : q ∈ b.cell <;> simp [i,j,F]
  rw [integral_indicator (a.cell_meas.inter b.cell_meas),cell,cell,prod_inter_prod,
    Ioc_inter_Ioc,max_self]
  unfold F
  rw [setIntegral_const,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real,Real.volume_real_Ioc_of_le (le_min a.t.coe_nonneg b.t.coe_nonneg),
    sub_zero,smul_eq_mul,Measure.real]
  ring

theorem brownian_covariance (c d : Channel n) (t u : ℝ≥0) :
    (∫ w, driver Wiener.version c t w * driver Wiener.version d u w
      ∂productLaw n Wiener.law) = min (t:ℝ) (u:ℝ) * ⟪unitDir c,unitDir d⟫ := by
  have l := driver_brownian Wiener.brownian c
  have r := driver_brownian Wiener.brownian d
  by_cases e : c = d
  · subst d
    have z := l.covariance_eval t u
    simp only [covariance,l.integral_eval,sub_zero] at z
    simpa [unitDir,EuclideanSpace.inner_single_left] using z
  have a : IndepFun (driver Wiener.version c t) (driver Wiener.version d u)
      (productLaw n Wiener.law) :=
    ((Wiener.paths n).indepFun e).comp (measurable_pi_apply t) (measurable_pi_apply u)
  rw [a.integral_fun_mul_eq_mul_integral (l.integrable_eval _).aestronglyMeasurable
        (r.integrable_eval _).aestronglyMeasurable,l.integral_eval]
  simp [unitDir,EuclideanSpace.inner_single_left,e]

theorem gram : ⟪a.H μ,b.H μ⟫ = ⟪a.K μ,b.K μ⟫ := by
  rw [a.gram_vector μ b,L2.inner_def]
  let F := fun w => driver Wiener.version a.c a.t w * driver Wiener.version b.c b.t w
  let U := (a.B ∩ b.B).indicator (fun _ => (1:ℝ))
  refine Eq.trans (b := ∫ q : Source n Ω, U q.1 * F q.2 ∂source n μ) ?_ ?_
  · unfold U; rw [source,integral_prod_mul,integral_indicator (a.meas.inter b.meas),setIntegral_const]
    simp only [F,brownian_covariance,smul_eq_mul,mul_one]
  apply integral_congr_ae
  filter_upwards [(a.sample_mem μ).coeFn_toLp,(b.sample_mem μ).coeFn_toLp] with q ea eb
  rw [K,K,ea,eb,sample,sample,Real.inner_apply]
  by_cases u : q.1 ∈ a.B <;> by_cases v : q.1 ∈ b.B <;> simp [u,v,U,F,W,mul_comm]

def lift : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 (source n μ) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

theorem lift_orthogonal (x : Lp ℝ 2 μ) : ⟪lift (n := n) μ x,a.K μ⟫ = 0 := by
  let U := a.B.indicator (x : Ω → ℝ)
  let V := driver Wiener.version a.c a.t
  rw [L2.inner_def]
  refine Eq.trans (b := ∫ q : Source n Ω, U q.1 * V q.2 ∂source n μ) ?_ ?_
  · apply integral_congr_ae
    have eq : (lift (n := n) μ x : Source n Ω → ℝ) =ᵐ[source n μ]
        (fun q => x q.1) := Lp.coeFn_compMeasurePreserving x measurePreserving_fst
    filter_upwards [eq,(a.sample_mem μ).coeFn_toLp] with q e ea
    rw [e,K,ea,sample,Real.inner_apply]
    by_cases u : q.1 ∈ a.B <;> simp [u,U,V,W,mul_comm]
  rw [source,integral_prod_mul,(driver_brownian Wiener.brownian a.c).integral_eval]
  simp

end Pulse
end KacLandau.SDE.Driver
end

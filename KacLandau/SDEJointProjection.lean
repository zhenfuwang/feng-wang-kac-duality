import KacLandau.SDEMeshLevy
import KacLandau.SDEJointFiltration

/-! # Reduction of the completed channel process to scalar Lévy tests -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Finset

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

/-- Conditional characteristic function of each full vector increment. -/
def JointCF (Y : Channel n → ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop :=
  ∀ (θ : Channel n → ℝ) (s t : ℝ≥0), s ≤ t → ∀ B, MeasurableSet[F s] B →
    (∫ q in B, Complex.exp (((∑ c, θ c * (Y c t q - Y c s q) : ℝ) : ℂ) * Complex.I) ∂μ) =
      (μ.real B : ℂ) * (Real.exp (-(∑ c, (θ c)^2) * ((t:ℝ)-s)/2) : ℂ)

def projected (Y : Channel n → ℝ≥0 → Ω → ℝ) (θ : Channel n → ℝ) (t : ℝ≥0) (q : Ω) :=
  ∑ c, θ c * Y c t q

omit [MeasurableSpace Ω] in
theorem projected_sub (Y : Channel n → ℝ≥0 → Ω → ℝ) (θ : Channel n → ℝ) (q : Ω) :
    projected Y θ t q - projected Y θ s q = ∑ c, θ c * (Y c t q - Y c s q) := by
  simp only [projected,mul_sub,sum_sub_distrib]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
    {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}
    (e : ∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ))
include e

theorem projected_centered (θ : Channel n → ℝ) (l : s ≤ t) {D : Set (Source n Ω)}
    (b : MeasurableSet[joint X m μ s] D) :
    (∫ q in D, projected Y θ t q - projected Y θ s q ∂source n μ) = 0 := by
  have h (c) : Integrable (fun q => Y c t q - Y c s q) (source n μ) := ((L.channel_mem I e c t).sub (L.channel_mem I e c s)).integrable
    (by norm_num)
  simp only [projected_sub]
  rw [integral_finsetSum _ (fun c _ => ((h c).const_mul (θ c)).integrableOn)]
  exact sum_eq_zero fun c _ => by rw [integral_const_mul,L.channel_centered I e c l b,mul_zero]

theorem projected_second (θ : Channel n → ℝ) (l : s ≤ t) {D : Set (Source n Ω)}
    (b : MeasurableSet[joint X m μ s] D) :
    (∫ q in D, (projected Y θ t q - projected Y θ s q)^2 ∂source n μ) =
      (source n μ).real D * ((∑ c, (θ c)^2) * ((t:ℝ)-s)) := by
  let Z (c) (q) := θ c * (Y c t q - Y c s q)
  have h (c) : MemLp (Z c) 2 (source n μ) :=
    ((L.channel_mem I e c t).sub (L.channel_mem I e c s)).const_mul (θ c)
  have k (c d) : IntegrableOn (fun q => Z c q * Z d q) D (source n μ) :=
    ((h c).integrable_mul (h d)).integrableOn
  have w (c d) :
      (∫ q in D, Z c q * Z d q ∂source n μ) =
        θ c * θ d * ((source n μ).real D * (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫)) := by
    unfold Z
    simp_rw [mul_mul_mul_comm (θ c) _ (θ d)]
    rw [integral_const_mul,L.channel_covariance I e c d l b]
  simp only [projected_sub,sq]
  change (∫ q in D, (∑ c, Z c q) * (∑ c, Z c q) ∂source n μ) = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  simp_rw [show ∀ q, (∑ x, ∑ i, Z i q * Z x q) = ∑ i, ∑ x, Z i q * Z x q from fun _ => sum_comm]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => k c d))]
  apply sum_congr rfl
  intro c _
  rw [integral_finsetSum _ (fun d _ => k c d),sum_eq_single c]
  · rw [w]
    simp [unitDir]
    ring
  · intro d _ j
    rw [w]
    simp [unitDir,EuclideanSpace.inner_single_left,Ne.symm j]
  · simp

theorem scalar_hyp (p : ∀ c t, Measurable (Y c t))
    (v : ∀ q c, Continuous (fun t => Y c t q)) (θ : Channel n → ℝ) :
    Levy.Hyp (joint X m μ) (projected Y θ) (source n μ) (∑ c, (θ c)^2) := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,fun t => ?_,?_,fun t => ?_,
    fun _ _ l _ b => ⟨L.projected_centered I e θ l b,L.projected_second I e θ l b⟩⟩
  · exact (Finset.measurable_sum _ (fun c _ =>
      (L.channel_adapted I e p c t).measurable.const_mul (θ c))).stronglyMeasurable
  · exact ae_of_all _ fun q => continuous_finsetSum _ fun c _ => continuous_const.mul (v q c)
  · exact memLp_finsetSum _ fun c _ => (L.channel_mem I e c t).const_mul (θ c)

end WienerIntegral
end KacLandau.SDE.Driver
end

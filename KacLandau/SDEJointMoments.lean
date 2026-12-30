import KacLandau.SDEJointFuture

/-! # Conditional first and second moments in the particle and auxiliary filtration -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace WienerIntegral
open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

variable {C : Set (Source n Ω)}

theorem joint_centered (c : Channel n) (l : s ≤ t)
    (b : MeasurableSet[enlarged n (Past X m) s] C) :
    (∫ q in C, L.candidate I c t q - L.candidate I c s q ∂source n μ) = 0 := by
  have i : Integrable (fun q => L.candidate I c t q - L.candidate I c s q) (source n μ) :=
    (((Lp.memLp _).sub (Lp.memLp _))).integrable (by norm_num)
  have h := project_eq b i (late_sections (L.increment_future I c l)) (r := 0)
    (fun _ a => by rw [mul_zero]; exact L.conditional_mean I c l a)
  exact h.trans (mul_zero _)

theorem joint_covariance (c d : Channel n) (l : s ≤ t)
    (b : MeasurableSet[enlarged n (Past X m) s] C) :
    (∫ q in C, (L.candidate I c t q - L.candidate I c s q) *
      (L.candidate I d t q - L.candidate I d s q) ∂source n μ) =
      (source n μ).real C * (((t:ℝ)-s) * ⟪unitDir c,unitDir d⟫) := by
  have p (a : Channel n) := (Lp.memLp (L.candidate I a t)).sub (Lp.memLp (L.candidate I a s))
  exact project_eq b ((p c).integrable_mul (p d))
    (late_sections ((L.increment_future I c l).mul (L.increment_future I d l)))
    (fun _ a => L.conditional_covariance I c d l a)

end WienerIntegral
end KacLandau.SDE.Driver
end

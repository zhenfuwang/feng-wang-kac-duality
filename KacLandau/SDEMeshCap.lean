import KacLandau.SDEMeshRelations

/-! # Uniform control by the one-time density cap -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


theorem row_mem (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) :
    MemLp (row γ f) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (row_meas γ d).aestronglyMeasurable]
  simp_rw [← real_inner_self_eq_norm_sq,inner_row]
  exact bracket_integrable_of_generator measurable_id
    (fun e k => Approx.generator_int lo hi e k) d j d j

/-- A bound uniform in time. This is available even when the noise
coefficient has a singularity on the collision diagonal. -/
structure Capped (X : ℝ≥0 → Ω → Config n) (μ : Measure Ω) (C : ℝ) : Prop where
  pos : 0 < C
  law : ∀ s, ∃ F : PDF (Config n), MeasurePreserving (X s) μ F.prob ∧ ∀ x, F x ≤ C

variable {C : ℝ} {Y : Config n → EuclideanSpace ℝ (Channel n)}
omit [IsProbabilityMeasure μ] in
theorem Capped.bound (H : Capped X μ C) (a : Measurable Y) (b : MemLp Y 2 volume)
    (s : ℝ≥0) : MemLp (Y ∘ X s) 2 μ ∧
    (∫ q, ‖Y (X s q)‖ ^ 2 ∂μ) ≤ C * ∫ x, ‖Y x‖ ^ 2 := by
  obtain ⟨F,w,k⟩ := H.law s
  have i := (memLp_two_iff_integrable_sq_norm b.1).mp b
  have d (x : Config n) := mul_le_mul_of_nonneg_right (k x) (sq_nonneg ‖Y x‖)
  have j : Integrable (fun x => F x * ‖Y x‖ ^ 2) := by
    refine (i.const_mul C).mono' (F.meas.aestronglyMeasurable.mul i.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (F.nonneg _) (sq_nonneg _))]
    exact d x
  have e : Integrable (fun x => ‖Y x‖ ^ 2) F.prob := F.expect_int.mpr j
  constructor
  · rw [memLp_two_iff_integrable_sq_norm (a.comp w.measurable).aestronglyMeasurable]
    exact w.integrable_comp_of_integrable e
  rw [mp_int w e,F.expect,← integral_const_mul]
  exact integral_mono j (i.const_mul C) d

end WienerIntegral
end KacLandau.SDE.Driver
end

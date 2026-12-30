import KacLandau.SDEMeshRelations

/-! # Strong convergence for completed gains -/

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


omit [IsProbabilityMeasure μ] in
theorem input_limit {g : ℕ → ℝ × Ω → E} {a : ℝ × Ω → E}
    {v : ℕ → NoiseSpace n μ} {w : NoiseSpace n μ}
    (p : ∀ k, (v k : ℝ × Ω → E) =ᵐ[ν] g k) (d : (w : ℝ × Ω → E) =ᵐ[ν] a)
    (c : Tendsto (fun k => ∫ u, ‖g k u - a u‖ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := c.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun k => ?_
  rw [← Real.sqrt_sq (norm_nonneg (v k - w)),← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [p k,d,Lp.coeFn_sub (v k) w] with u r s b
  rw [b,Pi.sub_apply,r,s,real_inner_self_eq_norm_sq]

theorem gain_closed {g : ℕ → ℝ × Ω → E} {a : ℝ × Ω → E}
    {z : ℕ → Source n Ω → ℝ} {b : Source n Ω → ℝ}
    (p : ∀ k, L.RepresentsGain I (g k) (z k)) (d : MemLp a 2 ν)
    (c : Tendsto (fun k => ∫ u, ‖g k u - a u‖ ^ 2 ∂ν) atTop (𝓝 0))
    (e : ∀ q, Tendsto (fun k => z k q) atTop (𝓝 (b q))) :
    L.RepresentsGain I a b := by
  choose v r w using p
  refine ⟨_,d.coeFn_toLp,?_⟩
  have l := input_limit r d.coeFn_toLp c
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((L.completed I).continuous.continuousAt.tendsto.comp l)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr w,h] with q rq sq
  exact tendsto_nhds_unique sq ((e q).comp hφ.tendsto_atTop |>.congr (fun k => (rq (φ k)).symm))

end WienerIntegral
end KacLandau.SDE.Driver
end

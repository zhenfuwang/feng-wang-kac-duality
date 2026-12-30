import KacLandau.SDEDriverSystemOrdered

/-! # The completed integral as a closed relation on representatives -/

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


/-- Representatives of the integrand and the gain, on the original and
extended spaces respectively. -/
def RepresentsGain (g : ℝ × Ω → E) (z : Source n Ω → ℝ) :=
  ∃ v : NoiseSpace n μ, (v : ℝ × Ω → E) =ᵐ[ν] g ∧
    (L.completed I v : Source n Ω → ℝ) =ᵐ[source n μ] z

theorem gain_sum {ι : Type*} (J : Finset ι)
    (g : ι → ℝ × Ω → E) (z : ι → Source n Ω → ℝ)
    (h : ∀ i, L.RepresentsGain I (g i) (z i)) :
    L.RepresentsGain I (fun u => ∑ i ∈ J, g i u) (fun q => ∑ i ∈ J, z i q) := by
  choose v d e using h
  refine ⟨∑ i ∈ J, v i,?_,?_⟩
  · filter_upwards [Lp.coeFn_finsetSum J v,
      (ae_ball_iff J.countable_toSet).mpr (fun i _ => d i)] with u a b
    rw [a,Finset.sum_apply]
    exact sum_congr rfl b
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum J (fun i => L.completed I (v i)),
      (ae_ball_iff J.countable_toSet).mpr (fun i _ => e i)] with u a b
  rw [a,Finset.sum_apply]
  exact sum_congr rfl b

theorem gain_scale {g : ℝ × Ω → E} {z : Source n Ω → ℝ}
    (h : L.RepresentsGain I g z) (r : ℝ) :
    L.RepresentsGain I (fun u => r • g u) (fun q => r * z q) := by
  obtain ⟨v,d,e⟩ := h
  refine ⟨r • v,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul r v,d] with u a b
    rw [a,Pi.smul_apply,b]
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul r (L.completed I v),e] with q a b
  rw [a,Pi.smul_apply,b,smul_eq_mul]

theorem gain_congr {g g' : ℝ × Ω → E} {z z' : Source n Ω → ℝ}
    (h : L.RepresentsGain I g z) (i : ∀ u, g u = g' u) (j : ∀ q, z q = z' q) :
    L.RepresentsGain I g' z' := by
  rwa [← funext i,← funext j]

end WienerIntegral
end KacLandau.SDE.Driver
end

import KacLandau.PrintedWitness
import KacLandau.PrintedAdmissible
import KacLandau.PrintedDivergence

/-! # Appendix A. The same initial density for the entire hard cutoff family -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Barrier

/-- Every member solves the divergence equation with the exact initial
product. The parameter controls both the cutoff radius and the viscosity. -/
theorem Family.equation {γ : ℝ} {χ : ℝ → ℝ} {P η : PDF Velocity} {k : Kernel η}
    {U : Series} (f : Family γ χ P k U) (c : Cut χ) (ε : ℝ) (s : 0 < ε) :
    U ε s 0 = prod (initial χ P k s) ∧
    (∀ t > 0, ∀ x, HasDerivAt (fun r => U ε s r x)
      (divergenceForm γ ε χ 2 (U ε s t) x) t) ∧
    ∀ {T : ℝ} {G : Path}, ClassicalSolution γ ε χ T G →
      G 0 = prod (initial χ P k s) → ∀ t ∈ Icc 0 T, G t = U ε s t := by
  obtain ⟨g,e⟩ := f ε s
  exact ⟨e,g.divergence s c,fun {T G} h a _ ht =>
    h.unique (g.classical T) s.le (fun t => (c.trunc.unit t).1) (a.trans e.symm) ht⟩

/-- Uniform divergence on bounded time intervals holds for every fixed
input law and every interaction exponent of the paper. -/
theorem no_uniform_bound {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {χ : ℝ → ℝ} (c : Cut χ) (P : PDF Velocity) {η : PDF Velocity} (k : Kernel η) :
    (∃ U, Family γ χ P k U) ∧
    ∀ U, Family γ χ P k U → ∀ T > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : 0 < ε, ∀ t ∈ Icc 0 T,
        ENNReal.ofReal L < rawFisher (U ε s t) :=
  ⟨family_exists lo hi c P k,fun _ f _ h => f.diverges c h⟩

/-- The cutoff, the input and the mollifier are common to all viscosities.
One viscosity suffices to contradict monotonicity along every member.
Divergence as the viscosity decreases concerns the unnormalized product. -/
theorem fixed_input_counterexample :
    ∃ (η : PDF Velocity) (k : Kernel η), ∀ δ > (0:ℝ),
      ∃ (P : PDF Velocity) (χ : ℝ → ℝ),
        ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧ NormalEnergy P ∧
        (∫ v : Velocity, v ∂P.prob) = 0 ∧ (∀ γ, FiniteFisher γ P ∧ HighMoment γ P) ∧
        Cut χ ∧ (∃ U, Family (-3) χ P k U) ∧
        ∃ ε ∈ Ioo (0:ℝ) δ, ∀ s : 0 < ε, ∀ U, ∀ f : Family (-3) χ P k U,
          Rises (f ε s).1 ∧
          (∃ t ∈ Ioo 0 ε, Integrable (integrandI (U ε s 0)) ∧
            Integrable (integrandI (U ε s t)) ∧
            (∫ x, integrandI (U ε s 0) x) < ∫ x, integrandI (U ε s t) x) ∧
          ∀ T > (0:ℝ), ∀ L : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u : 0 < r, ∀ t ∈ Icc 0 T,
            ENNReal.ofReal L < rawFisher (U r u t) := by
  obtain ⟨η,k,h⟩ := witness
  refine ⟨η,k,fun δ y => ?_⟩
  obtain ⟨P,χ,d,v,a,m,c,ε,e,j⟩ := h δ y
  refine ⟨P,χ,d,v,a,m,fun γ => ⟨compact_fisher d v γ,?_⟩,c,
    family_exists le_rfl (by norm_num) c P k,ε,e,?_⟩
  · refine ⟨momentOrder γ+1,by linarith,P.expect_int.mpr ?_⟩
    exact compact_moments d v _
  intro s U f
  have r := j s (f ε s).1 (f ε s).2
  exact ⟨r,r.integrals.2.2,fun _ z => f.diverges c z⟩

end KacLandau.Appendix.Printed
end

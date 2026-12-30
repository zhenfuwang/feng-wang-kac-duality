import KacLandau.AppendixContinuum

/-!
# The full viscosity family for bounded product data

Only the approximation of the initial law is indexed by an integer.
The cutoff scale and the viscosity in the equation are both ε itself.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier

variable {γ T M : ℝ} {n : ℕ}

/-- Select smooth initial data common to all particle numbers. For any
positive viscosity the classical existence input applies to these data.
The limit is uniform on the time slab for each admissible test. -/
theorem product_continuum (sol : ClassicalSolvability γ T n) (lo : -3 ≤ γ)
    (hi : γ ≤ 1) (p : 0 < T) (P : PDF Velocity) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) :
    ∃ (Q : ℝ → PDF Velocity) (F : ℝ → ℝ → Config n → ℝ) (G : ℝ → PDF (Config n)),
      (∀ k, Tendsto (fun ε => lOne (((Q ε).tensor k).val - (P.tensor k).val))
        (𝓝[>] 0) (𝓝 0)) ∧
      (∀ ε > 0, ClassicalSolution γ ε cutoffProfile T (F ε) ∧
        F ε 0 = ((Q ε).tensor n).val) ∧
      UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun ε t => ∫ x, F ε t x * φ x)
          (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨R,h,_⟩ := initial_regularization P m b
  let j (ε : ℝ) := ⌊ε⁻¹⌋₊
  let Q := R ∘ j
  have small : Tendsto j (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have w : WeakTests (fun ε => (Q ε).tensor n) (𝓝[>] 0) (P.tensor n) :=
    fun φ d k => (h.tensor_weak n φ d k).comp small
  have family (ε : ℝ) : ∃ U : ℝ → Config n → ℝ, 0 < ε →
      ClassicalSolution γ ε cutoffProfile T U ∧ U 0 = ((Q ε).tensor n).val ∧
      ContinuousOn (fun u : ℝ × Config n =>
        regularized γ ε cutoffProfile n (U u.1) u.2) (Icc 0 T ×ˢ univ) := by
    by_cases hp : 0 < ε
    · obtain ⟨U,u⟩ := sol ε hp ((Q ε).tensor n) (h.tensor_smooth (j ε) n)
        (h.tensor_gaussian (j ε) n)
      exact ⟨U,fun _ => u⟩
    exact ⟨0,fun t => (hp t).elim⟩
  choose F a using family
  have l : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  obtain ⟨G,g,y⟩ := classical_continuum_limit (F := F) (fun ε e => (a ε e.1).1)
    profile_truncation profile_smooth.continuous (fun r u _ => profile_zero r u)
    lo hi p w (pow_pos (initialCap_pos m) n) (pdf_tensor_cap (b.mono fun _ e => e.trans l) n)
    (fun ε e => (a ε e.1).2.1) (fun ε _ => h.tensor_cap (j ε) n)
    (fun ε e => (a ε e.1).2.2)
  exact ⟨Q,F,G,fun k => (h.tensor_lOne k).comp small,
    fun ε e => ⟨(a ε e).1,(a ε e).2.1⟩,g,y⟩

end KacLandau.Appendix
end

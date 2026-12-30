import KacLandau.ParabolicTight
import KacLandau.AppendixContinuum

/-!
# Construction and full vanishing-viscosity limit for bounded initial data

Both the positive-viscosity laws and their limit are constructed. The initial
data may depend on the viscosity and need not have product structure.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier

variable {γ T M : ℝ} {n : ℕ} {χ : ℝ → ℝ}

theorem viscous_family (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < T) {P : ℝ → PDF (Config n)} {P₀ : PDF (Config n)}
    (initial : WeakTests P (𝓝[>] 0) P₀) (m : 0 < M)
    (b : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᵐ x, P ε x ≤ M) :
    ∃ (F : ℝ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ ε ∈ Ioc (0:ℝ) 1, IntegratedWeak (regularized γ ε χ n) T (P ε) (F ε) ∧
        ∀ t x, F ε t x ≤ M) ∧
      UniqueIntegrated (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun ε t => ∫ x, φ x ∂(F ε t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  have a (ε : ℝ) : ∃ U : ℝ → PDF (Config n), ε ∈ Ioc 0 1 →
      IntegratedWeak (regularized γ ε χ n) T (P ε) U ∧ ∀ t x, U t x ≤ M := by
    by_cases e : ε ∈ Ioc (0:ℝ) 1
    · obtain ⟨U,u,v⟩ := ViscousWalk.solution e.1 cut lo hi m (cap ε e)
      exact ⟨U,fun _ => ⟨v T p,u⟩⟩
    exact ⟨fun _ => P ε,fun i => (e i).elim⟩
  choose F h using a
  obtain ⟨G,g,w⟩ := continuum_limit (F := F) (fun ε e => (h ε e).1) cut lo hi initial m b
    (fun ε e t _ => ae_of_all _ ((h ε e).2 t)) p
  exact ⟨F,G,h,g,w⟩

theorem product_viscous_family (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (P : PDF Velocity) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) :
    ∃ (Q : ℝ → PDF Velocity) (F : ℝ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ k, Tendsto (fun ε => lOne (((Q ε).tensor k).val - (P.tensor k).val))
        (𝓝[>] 0) (𝓝 0)) ∧
      (∀ ε ∈ Ioc (0:ℝ) 1, IntegratedWeak (regularized γ ε cutoffProfile n) T
        ((Q ε).tensor n) (F ε) ∧ ∀ t x, F ε t x ≤ initialCap M ^ n) ∧
      UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun ε t => ∫ x, φ x ∂(F ε t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨R,h,_⟩ := initial_regularization P m b
  let j (ε : ℝ) := ⌊ε⁻¹⌋₊
  let Q := R ∘ j
  have small : Tendsto j (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have w : WeakTests (fun ε => (Q ε).tensor n) (𝓝[>] 0) (P.tensor n) :=
    fun φ d k => (h.tensor_weak n φ d k).comp small
  have l : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  obtain ⟨F,G,g⟩ := viscous_family profile_truncation lo hi p w (pow_pos (initialCap_pos m) n)
    (pdf_tensor_cap (b.mono fun _ e => e.trans l) n) (fun ε _ => ae_of_all _ (h.tensor_cap (j ε) n))
  exact ⟨Q,F,G,fun k => (h.tensor_lOne k).comp small,g⟩

end KacLandau.Appendix
end

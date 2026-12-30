import KacLandau.ParabolicSpaceLimit
import KacLandau.AppendixProductLimit
import KacLandau.JointFullArticle

/-! # Appendix A with one approximating product datum for all particle numbers -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier Parabolic Parabolic.Interior

variable {M : ℝ}

/-- Choose the one-particle regularization before choosing the particle count,
the interaction exponent or the final time. Both the viscosity and the length
scale in the collision cutoff equal the real parameter ε. Fisher monotonicity
is asserted for the limiting master solution. -/
theorem product_classical (P : PDF Velocity) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) :
    ∃ Q : ℝ → PDF Velocity,
      (∀ k, Tendsto (fun ε => lOne (((Q ε).tensor k).val - (P.tensor k).val))
        (𝓝[>] 0) (𝓝 0)) ∧
      ∀ (n : ℕ) (γ : ℝ), -3 ≤ γ → γ ≤ 1 → ∃ F : ℝ → ℝ → PDF (Config n),
        (∀ ε > 0, F ε 0 = (Q ε).tensor n ∧
          Enhanced γ ε cutoffProfile (fun t => (F ε t).val) ∧
          (∀ t, Exchangeable (F ε t).prob) ∧
          (∀ t ≥ 0, ∀ x, F ε t x ∈ Ioc 0 (initialCap M ^ n)) ∧
          (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T ((Q ε).tensor n) (F ε))) ∧
        ∀ T > 0, ∃ G : ℝ → PDF (Config n), UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
          AntitoneOn (fun t => (G t).jointFisher) (Icc 0 T) ∧
          ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ C : ℝ, ∀ x, |φ x| ≤ C) →
            TendstoUniformlyOn (fun ε t => ∫ x, φ x ∂(F ε t).prob)
              (fun t => ∫ x, φ x ∂(G t).prob) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨R,h,_⟩ := initial_regularization P m b
  let j (ε : ℝ) := ⌊ε⁻¹⌋₊
  let Q := R ∘ j
  have small : Tendsto j (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨Q,fun k => (h.tensor_lOne k).comp small,fun n γ lo hi => ?_⟩
  have family (ε : ℝ) : ∃ U : ℝ → PDF (Config n), 0 < ε →
      U 0 = (Q ε).tensor n ∧ Enhanced γ ε cutoffProfile (fun t => (U t).val) ∧
      (∀ t, Exchangeable (U t).prob) ∧
      (∀ t ≥ 0, ∀ x, U t x ∈ Ioc 0 (initialCap M ^ n)) ∧
      (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T ((Q ε).tensor n) U) := by
    by_cases hp : 0 < ε
    · have cut : ViscousWalk.Profile cutoffProfile := profile_truncation
      have rate : SmoothRate γ ε cutoffProfile n := smooth_rate γ hp profile_smooth profile_zero
      obtain ⟨c,A,cp,u⟩ := h.tensor_gaussian (j ε) n
      obtain ⟨G,_,eq,_,_,_,_,_,d,v,_⟩ :=
        enhanced_gaussian lo hi hp cut rate (h.tensor_smooth (j ε) n) cp u
      obtain ⟨F,e,f,l,w,r,y⟩ := classical_bounded lo hi hp cut rate
        (h.tensor_smooth (j ε) n) (pow_pos (initialCap_pos m) n) (h.tensor_cap (j ε) n)
      have sym := tensor_exchangeable (Q ε) n
      refine ⟨F,fun _ => ⟨f,e,r sym,fun t ht x => ⟨?_,l t x⟩,w⟩⟩
      have q := y t _ (d.classical t) (congrArg PDF.val eq) (right_mem_Icc.mpr ht)
      exact (v t ht x).trans_eq (congrFun q x)
    exact ⟨fun _ => P.tensor n,fun e => (hp e).elim⟩
  choose F d using family
  refine ⟨F,d,fun T p => ?_⟩
  have w : WeakTests (fun ε => (Q ε).tensor n) (𝓝[>] 0) (P.tensor n) :=
    fun φ u k => (h.tensor_weak n φ u k).comp small
  have l : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  obtain ⟨G,g,y⟩ := classical_continuum_limit (F := fun ε t => (F ε t).val)
    (fun ε e => (d ε e.1).2.1.classical T) profile_truncation profile_smooth.continuous
    (fun r u _ => profile_zero r u) lo hi p w (pow_pos (initialCap_pos m) n)
    (pdf_tensor_cap (b.mono fun _ e => e.trans l) n)
    (fun ε e => congrArg PDF.val (d ε e.1).1) (fun ε _ => h.tensor_cap (j ε) n)
    (fun ε e => (d ε e.1).2.1.rhs.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
  exact ⟨G,g,g.toIntegratedWeak.jointFisher_tensor lo hi,
    fun φ q => (y φ q).congr (Eventually.of_forall fun ε t _ => (F ε t).expect φ |>.symm)⟩

end KacLandau.Appendix
end

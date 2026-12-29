import KacLandau.EntropyBalanceIdentification
import KacLandau.AppendixInitialLimit

/-!
# Joint construction of the forward solution and its entropy estimates

Use the classical existence hypothesis on a slightly larger time interval.
This preserves the two-sided time derivative at the final endpoint when
the scalar functions are turned into probability densities.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Appendix
open Barrier Barrier.Entropy

variable {n : ℕ} {γ T M : ℝ} {χ : ℝ → ℝ}
  {P : PDF Velocity} {Q : ℕ → PDF Velocity}

theorem classical_restriction {F : ℝ → Config n → ℝ} {U : ℝ → PDF (Config n)} {ε : ℝ}
    (a : ClassicalSolution γ ε χ (T + 1) F)
    (r : ∀ t ∈ Icc 0 (T + 1), (U t).val = F t) :
    ClassicalSolution γ ε χ T (fun t => (U t).val) := by
  have k : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc_right (by linarith)
  obtain ⟨C,c⟩ := a.bounded
  refine ⟨(a.cont.mono (Set.prod_mono k (Subset.refl _))).congr ?_,⟨C,?_⟩,?_,?_⟩
  · exact fun z hz => congrFun (r z.1 (k hz.1)) z.2
  · intro t ht x
    rw [r _ (k ht)]
    exact c _ (k ht) x
  · intro t ht
    rw [r _ (k (Ioc_subset_Icc_self ht))]
    exact a.smooth _ ⟨ht.1,(k (Ioc_subset_Icc_self ht)).2⟩
  intro t ht x
  rw [r _ (k (Ioc_subset_Icc_self ht))]
  have b : t < T + 1 := ht.2.trans_lt (by linarith)
  apply (a.equation t ⟨ht.1,b.le⟩ x).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 b] with s hs
  exact congrFun (r s hs) x

theorem InitialApproximation.entropy_flows (h : InitialApproximation P M Q)
    (sol : ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) :
    ∃ U : ℕ → ℝ → PDF (Config n), (∀ j, U j 0 = (Q j).tensor n) ∧
      (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ t ∈ Icc 0 T, Balance γ cutoffProfile U t) := by
  choose F a init rhs using fun j => sol (radius j) (radius_pos j) ((Q j).tensor n)
    (h.tensor_smooth j n) (h.tensor_gaussian j n)
  have c : Cut cutoffProfile := ⟨profile_truncation,profile_smooth.continuous,
    fun r l _ => profile_zero r l⟩
  have b : 0 ≤ T + 1 := by linarith
  choose U _ r _ using fun j => regularized_law (a j) c.toTruncation c.cont c.near
    lo hi b (init j) (h.tensor_cap j n) (rhs j)
  have e (j : ℕ) : U j 0 = (Q j).tensor n := by
    have k : (U j 0).val = ((Q j).tensor n).val :=
      (r j 0 (left_mem_Icc.mpr b)).trans (init j)
    exact (show ∀ X Y : PDF (Config n), X.val = Y.val → X = Y from by
      rintro ⟨x,_,_,_,_⟩ ⟨y,_,_,_,_⟩ eq
      congr) _ _ k
  have u (j : ℕ) : Flow γ (radius j) cutoffProfile T (U j) := by
    refine Flow.of_gaussian (classical_restriction (a j) (r j)) c (radius_pos j)
      (h.gaussian j) (e j) ?_
    have k : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc_right (by linarith)
    refine ((rhs j).mono (Set.prod_mono k (Subset.refl _))).congr ?_
    intro z hz
    dsimp only
    rw [r j _ (k hz.1)]
  exact ⟨U,e,u,fun _ ht => balance_of_flows u ht⟩

/-- The same regularized probability laws simultaneously satisfy the exact
balance and converge to the solution of the untruncated weak equation. -/
theorem InitialApproximation.joint_limit (h : InitialApproximation P M Q)
    (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M)
    (sol : ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) :
    ∃ (U : ℕ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ j, U j 0 = (Q j).tensor n) ∧ (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ t ∈ Icc 0 T, Balance γ cutoffProfile U t) ∧
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨U,e,u,d⟩ := h.entropy_flows sol lo hi p
  obtain ⟨G,w,v⟩ := h.limit m b profile_truncation profile_smooth.continuous
    (fun r l _ => profile_zero r l) lo hi p (fun j s => (U j s).val) (fun j => (u j).pde)
    (fun j => congrArg PDF.val (e j)) (fun j => (u j).rhs)
  refine ⟨U,G,e,u,d,w,fun φ i => ?_⟩
  simp_rw [PDF.expect (U _ _)]
  exact v φ i

end KacLandau.Appendix
end

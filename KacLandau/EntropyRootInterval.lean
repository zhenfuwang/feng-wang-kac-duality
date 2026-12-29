import KacLandau.EntropyRootFlow

/-!
# Entropy estimates on arbitrary subintervals

The angular variational estimate applies to correlated starting laws.
After a restart one translates the measurable time partition. Uniqueness
of the original Cauchy problem then transfers the bound to its solution.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier Barrier.Entropy

variable {n k : ℕ} {γ T s t M : ℝ} {P : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem ClassicalSolvability.shorten (a : ClassicalSolvability γ T n)
    (h : t ≤ T) : ClassicalSolvability γ t n := by
  intro ε he R d g
  obtain ⟨F,u,v,r⟩ := a ε he R d g
  obtain ⟨M,b⟩ := u.bounded
  have q := Set.prod_mono (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right h)
    (Subset.refl (univ : Set (Config n)))
  have j : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right h
  exact ⟨F,⟨u.cont.mono q,⟨M,fun _ hs => b _ (Icc_subset_Icc_right h hs)⟩,
    fun _ hs => u.smooth _ (j hs),fun _ hs => u.equation _ (j hs)⟩,v,r.mono q⟩

/-- The entropy estimate from arbitrary bounded configuration data,
without an independence assumption and without uniqueness. -/
theorem correlated_entropy (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T)
    (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ F, IntegratedWeak (landauMaster γ n) T P F ∧ PairContinuous T F ∧
      ∀ t ∈ Icc 0 T, IsLUB (⋃ k, costs γ F t k) (dissipation γ F t) ∧
        (F t).entropy + dissipation γ F t ≤ P.entropy := by
  obtain ⟨Q,h⟩ := Restart.prepare ip m b
  obtain ⟨U,F,e,u,q,w,l⟩ := h.limit m b sol lo hi p
  refine ⟨F,w,fun φ i => (l φ i).continuousOn
    (Frequently.of_forall fun j => (u j).pair_continuous φ i),fun t ht => ?_⟩
  have d := PDF.same_entropy w.initial
  have y : Tendsto (fun j => ∫ x, energy x ∂(U j 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(F 0).prob)) := by
    simp_rw [e,w.initial]
    exact h.moment_limit.mono_left subnet_le
  have a : Tendsto (fun j => (U j 0).entropy) subnet (𝓝 (F 0).entropy) := by
    simp_rw [e,d]
    exact h.entropy_limit.mono_left subnet_le
  have r (j x) : U j 0 x ≤ Restart.cap n M := by rw [e]; exact h.bounded j x
  have z := entropy_inequality u w ht (Restart.cap_ge n m).1 r (q _ ht)
    (by rw [w.initial]; exact ip) y l a
  exact ⟨z.1,z.2.2.2.trans_eq d⟩

theorem shift_step {u : ℝ → Config n → ℝ} (a : Step γ k u) (s : ℝ) :
    Step γ k (fun r => u (r+s)) := by
  induction a with
  | zero => exact .zero
  | fixed f => exact .fixed f
  | split d e _ _ i j =>
    classical
    have r := Step.split ((fun y => y+s) ⁻¹' d)
      (e.preimage (measurable_id.add_const s)) i j
    convert r using 1
    funext y
    by_cases h : y+s ∈ d <;> simp [h]

theorem interval_cost (a : UniqueIntegrated (landauMaster γ n) T P G)
    (sol : ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (ip : Integrable energy P.prob) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    {u : ℝ → Config n → ℝ} (h : Step γ k u) :
    (G t).entropy + (∫ r in Ioc s t, value G u r) ≤ (G s).entropy := by
  rcases ht.1.eq_or_lt with e|e
  · simp [← e]
  have z := e.trans_le ht.2
  obtain ⟨_,m,b⟩ := a.cap (hs.1.trans_lt z)
  have r := (a.momentum_energy hs ip).2.1
  obtain ⟨F,w,_,y⟩ := correlated_entropy (sol.shorten
    (show T-s+1 ≤ T+1 by linarith [hs.1])) lo hi (sub_pos.mpr z).le r m.le (b s hs)
  have eq (v : ℝ) (hv : v ∈ Icc s T) := a.restart ⟨hs.1,z⟩ w hv
  have q : (∫ y in Ioc s t, value G u y) = action F (t-s) (fun y => u (y+s)) := by
    let B := value F (fun y => u (y+s))
    have j : (∫ y in Ioc s t, value G u y) = ∫ y in Ioc s t, B (y-s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      simp only [B,value,eq v ⟨hv.1.le,hv.2.trans ht.2⟩,sub_add_cancel]
    rw [j,← intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_comp_sub_right,
      sub_self,intervalIntegral.integral_of_le (sub_nonneg.mpr ht.1)]
    rfl
  obtain ⟨d,f⟩ := y (t-s) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  rw [q,← PDF.same_entropy (eq t ht)]
  exact (add_le_add le_rfl (d.1 (mem_iUnion.mpr ⟨k,_,shift_step h s,rfl⟩))).trans f

end KacLandau.Appendix
end

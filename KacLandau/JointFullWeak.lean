import KacLandau.JointFullTransfer
import KacLandau.JointRecoverySymmetry

/-! # Fisher monotonicity of bounded exchangeable weak master solutions -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
open JointFisher.Recovery
variable {n : ℕ} {M T γ t : ℝ} {P : PDF (Config n)} {F : ℝ → PDF (Config n)}

/-- The approximation permits correlated data, zeros and infinite information.
The initial exchangeability assumption applies to the law, so changing a
representative on a null set does not affect the result. -/
theorem IntegratedWeak.jointFisher_le_exchangeable
    (g : IntegratedWeak (landauMaster γ n) T P F) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : Exchangeable P.prob) (ht : t ∈ Icc 0 T) :
    (F t).jointFisher ≤ P.jointFisher := by
  rcases (ht.1.trans ht.2).eq_or_lt with h|h
  · rw [le_antisymm (ht.2.trans_eq h.symm) ht.1,PDF.same_jointFisher g.initial]
  obtain ⟨M,p,b⟩ := g.cap h
  have y : ∀ᵐ x, P x ≤ M :=
    (b 0 (left_mem_Icc.mpr h.le)).mp ((PDF.same g.initial).mono fun _ a c => a ▸ c)
  have v : 0 ≤ Equilibrium.cap ^ n :=
    pow_nonneg (zero_le_one.trans Equilibrium.cap_one) _
  exact weak_fisher_of_recovery g lo hi h (law_tests P) (add_pos_of_pos_of_nonneg p v)
    (y.mono fun _ hx => hx.trans (le_add_of_nonneg_right v)) (law_bound y)
    (upper_approximation P) (law_smooth P) (law_gaussian P) (law_exchange e) ht

/-- Appendix A. The full joint Fisher information decreases at every pair
of times throughout the range of potentials, including Coulomb. -/
theorem IntegratedWeak.jointFisher_antitone_exchangeable
    (g : IntegratedWeak (landauMaster γ n) T P F) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : Exchangeable P.prob) :
    AntitoneOn (fun t => (F t).jointFisher) (Icc 0 T) := by
  intro s hs t ht h
  rcases h.eq_or_lt with k|k
  · subst t; exact le_rfl
  have r := k.trans_le ht.2
  have p := hs.1.trans_lt r
  have u := g.unique_master lo hi p
  obtain ⟨_,_,b⟩ := g.cap p
  obtain ⟨G,v⟩ := Appendix.well_posed lo hi (sub_pos.mpr r) (P := F s) (b s hs)
  have q := JointFisher.Angular.Full.exchange g lo hi e hs
  change (F t).jointFisher ≤ (F s).jointFisher
  rw [← PDF.same_jointFisher (u.restart ⟨hs.1,r⟩ v.toIntegratedWeak ⟨h,ht.2⟩)]
  exact v.toIntegratedWeak.jointFisher_le_exchangeable lo hi q
    ⟨sub_nonneg.mpr h,sub_le_sub_right ht.2 _⟩

theorem CbWeak.jointFisher_antitone_exchangeable (g : CbWeak γ T P F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T) (e : Exchangeable P.prob) :
    AntitoneOn (fun t => (F t).jointFisher) (Icc 0 T) :=
  ((integrated_iff p (fun φ d k => (master_consistent lo hi n φ d k).int')).mpr
    (g.compact p)).jointFisher_antitone_exchangeable lo hi e

end KacLandau
end

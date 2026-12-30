import KacLandau.JointFisherLimit

/-! # Joint Fisher monotonicity for Maxwell molecules in Appendix A -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


/-- Construction from a bounded joint density by discrete Maxwell rotations.
The input need not have finite energy or finite Fisher information. -/
theorem Appendix.exists_jointFisher_le_initial (p : 0 < T) (b : ∀ᵐ x, P x ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster 0 n) T P G ∧
      ∀ t, (G t).jointFisher ≤ P.jointFisher := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := P) (lt_max_of_lt_left (show (0:ℝ) < 1 by norm_num))
    (b.mono fun _ hx => hx.trans (le_max_right _ _))
  have r := collision_reversible 0 n
  have d := collision_conservative 0 n
  choose G l using a.exists_limit r (shells n) (fun j i => d _ (shell_radial n i) j)
  have q := master_consistent (show (-3:ℝ) ≤ 0 by norm_num) zero_le_one n
  have u := (integrated_iff p (fun φ z k => (q φ z k).int')).mpr (q.weak l)
  exact ⟨G,u,fun t => (l t).jointFisher_le⟩

/-- Monotonicity of the full Euclidean Fisher information at every pair
of times, for any bounded integrated weak solution with Maxwell kernel.
This statement allows correlated initial laws and every particle number. -/
theorem IntegratedWeak.jointFisher_antitone
    (a : IntegratedWeak (landauMaster 0 n) T P F) :
    AntitoneOn (fun t => (F t).jointFisher) (Icc 0 T) := by
  intro s hs t ht h
  rcases h.eq_or_lt with e|e
  · subst t; exact le_rfl
  have r := e.trans_le ht.2
  have u := a.unique_master (by norm_num) zero_le_one (hs.1.trans_lt r)
  obtain ⟨_,_,b⟩ := u.cap (hs.1.trans_lt r)
  obtain ⟨G,v,k⟩ := Appendix.exists_jointFisher_le_initial (sub_pos.mpr r) (b s hs)
  change (F t).jointFisher ≤ (F s).jointFisher
  rw [← PDF.same_jointFisher (u.restart ⟨hs.1,r⟩ v ⟨h,ht.2⟩)]
  exact k _

theorem IntegratedWeak.jointFisher_le_initial
    (a : IntegratedWeak (landauMaster 0 n) T P F) (ht : t ∈ Icc 0 T) :
    (F t).jointFisher ≤ P.jointFisher :=
  (a.jointFisher_antitone (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans_eq
    (PDF.same_jointFisher a.initial)

end KacLandau
end

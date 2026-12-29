import KacLandau.EntropyRootRestart

/-!
# Entropy decrease for the weak collision limit

This argument requires no classical parabolic existence theorem.
At a fixed starting time, reversibility and Jensen's inequality give an
entropy estimate for the entire collision approximation. For a unique
integrated solution we may restart at any intermediate time.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau

variable {n : ℕ} {M γ T : ℝ} {P Q : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem PDF.same_entropy {X : Type*} [MeasureSpace X] {p q : PDF X} (h : p.prob = q.prob) :
    p.entropy = q.entropy :=
  integral_congr_ae ((PDF.same h).mono fun _ hx => congrArg (fun y => y * log y) hx)

theorem Scheme.Limit.entropy_le {t : ℝ} {a : Scheme.Start P M}
    (l : Scheme.Limit a (collision_reversible γ n) t Q)
    (ip : Integrable energy P.prob) (hm : 1 ≤ M) (iq : Integrable energy Q.prob)
    (e : (∫ x, energy x ∂Q.prob) = ∫ x, energy x ∂P.prob) :
    Q.entropy ≤ P.entropy := by
  let F := fun m => a.evolve (collision_reversible γ n) m t
  have b (m) : ∀ᵐ x, F m x ≤ M := ae_of_all _ (a.cap _ m t)
  have k (m) : Integrable energy (F m).prob ∧
      (∫ x, energy x ∂(F m).prob) = ∫ x, energy x ∂P.prob :=
    a.iterate_energy ip γ m ((collisions γ n).count m t)
  have w (f : Config n → ℝ) (i : Integrable f) :
      Tendsto (fun m => ∫ x, f x ∂(F m).prob) subnet (𝓝 (∫ x, f x ∂Q.prob)) := by
    rw [l.forward i]
    simp only [PDF.expect]
    exact a.forward _ _ t i
  have j : Tendsto (fun m => ∫ x, energy x ∂(F m).prob) subnet (𝓝 (∫ x, energy x ∂Q.prob)) := by
    rw [e]
    exact tendsto_const_nhds.congr (fun m => (k m).2.symm)
  by_contra! bad
  obtain ⟨m,h⟩ := (Barrier.entropy_lower hm b l.cap (fun m => (k m).1) iq w j bad).exists
  exact h.not_ge (a.iterate_entropy ip hm γ m ((collisions γ n).count m t))

/-- A weak solution exists from any bounded, finite-energy configuration
density and has entropy at most that of this initial law. -/
theorem Appendix.exists_entropy_le_initial (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (ip : Integrable energy P.prob) (b : ∀ᵐ x, P x ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T P G ∧
      ∀ t ∈ Icc 0 T, (G t).entropy ≤ P.entropy := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := P) (lt_max_of_lt_left (show (0:ℝ) < 1 by norm_num))
    (b.mono fun _ hx => hx.trans (le_max_right _ _))
  have r := collision_reversible γ n
  have d := collision_conservative γ n
  choose F l using a.exists_limit r (shells n) (fun j i => d _ (shell_radial n i) j)
  have q := master_consistent lo hi n
  have u := (integrated_iff p (fun φ z k => (q φ z k).int')).mpr (q.weak l)
  refine ⟨F,u,fun t ht => ?_⟩
  obtain ⟨_,i,_,e⟩ := u.momentum_energy ht ip
  exact (l t).entropy_le ip (le_max_left _ _) i e

/-- Monotonicity on every subinterval follows from uniqueness for the
original datum alone. There is no smoothness, product structure or
strict positivity hypothesis on that datum. -/
theorem UniqueIntegrated.entropy_antitone (a : UniqueIntegrated (landauMaster γ n) T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (ip : Integrable energy P.prob) :
    AntitoneOn (fun t => (G t).entropy) (Icc 0 T) := by
  intro s hs t ht h
  rcases h.eq_or_lt with e|e
  · exact le_of_eq (congrArg (fun r => (G r).entropy) e.symm)
  have r := e.trans_le ht.2
  obtain ⟨_,_,b⟩ := a.cap (hs.1.trans_lt r)
  have j := (a.momentum_energy hs ip).2.1
  obtain ⟨F,u,k⟩ := Appendix.exists_entropy_le_initial lo hi (sub_pos.mpr r) j (b s hs)
  change (G t).entropy ≤ (G s).entropy
  rw [← PDF.same_entropy (a.restart ⟨hs.1,r⟩ u ⟨h,ht.2⟩)]
  exact k _ ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩

end KacLandau
end

import KacLandau.EntropyRootCorrelated

/-!
# Viscous flows and weak limits for correlated input laws

Only the existing solvability hypothesis is needed. In particular the
starting law at a restart time is allowed to have zeros.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix.Restart
open Barrier Barrier.Entropy

variable {n : ℕ} {γ T M : ℝ} {P : PDF (Config n)} {Q : ℕ → PDF (Config n)}

theorem Prepared.flow (h : Prepared P M Q) (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (j : ℕ) :
    ∃ U : ℝ → PDF (Config n), U 0 = Q j ∧ Flow γ (radius j) cutoffProfile T U ∧
      IntegratedWeak (regularized γ (radius j) cutoffProfile n) T (Q j) U ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ x, U t x ≤ cap n M := by
  obtain ⟨F,a,init,rhs⟩ := sol (radius j) (radius_pos j) (Q j) (h.smooth j) (h.sandwich j)
  have c : Cut cutoffProfile := ⟨profile_truncation,profile_smooth.continuous,
    fun r l _ => profile_zero r l⟩
  have b : 0 ≤ T + 1 := by linarith
  obtain ⟨U,w,r,t⟩ := regularized_law a c.toTruncation c.cont c.near lo hi b init
    (h.bounded j) rhs
  have e : U 0 = Q j := by
    have y : (U 0).val = (Q j).val := (r 0 (left_mem_Icc.mpr b)).trans init
    exact (show ∀ X Y : PDF (Config n), X.val = Y.val → X = Y from by
      rintro ⟨x,_,_,_,_⟩ ⟨y,_,_,_,_⟩ eq
      congr) _ _ y
  have k : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc_right (by linarith)
  have u := classical_restriction a r
  refine ⟨U,e,⟨c,radius_pos _,u,?_,?_,by rw [e]; exact h.moment j⟩,
    ⟨w.initial,⟨cap n M,(ae_restrict_mem measurableSet_Icc).mono fun _ hx => t _ (k hx)⟩,?_⟩,
    fun _ ht => t _ (k ht)⟩
  · refine (rhs.mono (Set.prod_mono k (Subset.refl _))).congr ?_
    intro z hz
    dsimp only
    rw [r _ (k hz.1)]
  · obtain ⟨q,_,l,z⟩ := h.sandwich j
    have v : GaussianBounds Equilibrium.law := ⟨1,1,one_pos,fun _ => by simp⟩
    obtain ⟨C,_,aC,bC⟩ := initial_gaussian v n
    have h₀ (x) : gaussian (q*C) 1 x ≤ U 0 x := by
      rw [e]
      refine le_trans ?_ (z x).1
      exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (bC x).1 l.le)
    intro s hs x
    have m := (gaussian_solution γ (q*C) T cutoffProfile (radius_pos j).le).comparison
      u (radius_pos j).le (fun r => (c.unit r).1) (fun z => by simpa using h₀ z) hs x
    exact (mul_pos (mul_pos l aC) (exp_pos _)).trans_le m
  intro φ d z
  exact ⟨(w.equation _ d z).1.mono_set k,fun s hs => (w.equation _ d z).2 s (k hs)⟩

theorem Prepared.limit (h : Prepared P M Q) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M)
    (sol : ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) :
    ∃ (U : ℕ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ j, U j 0 = Q j) ∧ (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ s ∈ Icc 0 T, ∀ x, G s x ≤ cap n M) ∧
      IntegratedWeak (landauMaster γ n) T P G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  choose U e u w d using h.flow sol lo hi p
  have z := cap_ge n m
  have a : Approximation γ cutoffProfile T Q U := w
  obtain ⟨R,v,l⟩ := a.exists_limit profile_truncation lo hi h.weak (zero_lt_one.trans_le z.1)
    (b.mono fun _ hx => hx.trans z.2) d
  have q (j x) : U j 0 x ≤ cap n M := by rw [e]; exact h.bounded j x
  have y (s) : ∃ S : PDF (Config n), S.prob = (R s).prob ∧
      (s ∈ Icc 0 T → ∀ x, S x ≤ cap n M) := by
    by_cases hs : s ∈ Icc 0 T
    · obtain ⟨S,r,k⟩ := bounded_representative (R s) z.1 (limit_cap u z.1 q l hs)
      exact ⟨S,r,fun _ => k⟩
    exact ⟨R s,rfl,fun t => (hs t).elim⟩
  choose G r k using y
  refine ⟨U,G,e,u,k,⟨(r 0).trans v.initial,
    ⟨cap n M,(ae_restrict_mem measurableSet_Icc).mono fun _ hs => ae_of_all _ (k _ hs)⟩,?_⟩,?_⟩
  · intro φ i j
    simp_rw [r]
    exact v.equation φ i j
  intro φ i
  simp_rw [r]
  exact l φ i

end KacLandau.Appendix.Restart
end

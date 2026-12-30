import KacLandau.ParabolicSpaceSolvability
import KacLandau.EntropyRootDissipation

/-! # Appendix A. From smooth regularized flows to the entropy inequality

The law at time zero may have correlations and zeros. One family of
smooth positive approximants satisfies the exact entropy balances and
converges to the unique integrated solution. Its projected square-root
gradient represents the dissipation simultaneously on all subintervals.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier Parabolic Parabolic.Interior

variable {n : ℕ} {P : PDF (Config n)} {γ ε M c A : ℝ} {χ : ℝ → ℝ}

open Barrier.Entropy

variable {T : ℝ}

/-- On a finite interval choose the global smooth extensions of the
approximants by classical uniqueness. -/
theorem Restart.Prepared.classical_limit {Q : ℕ → PDF (Config n)}
    (h : Restart.Prepared P M Q) (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (U : ℕ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ j, U j 0 = Q j) ∧
      (∀ j, Enhanced γ (radius j) cutoffProfile (fun t => (U j t).val)) ∧
      (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, G t x ≤ Restart.cap n M) ∧
      IntegratedWeak (landauMaster γ n) T P G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨V,G,i,a,q,w,l⟩ := h.limit m b (classical_solvability lo hi _ _) lo hi p
  have d := zero_lt_one.trans_le (Restart.cap_ge n m).1
  choose U u e _ _ _ z using fun j => classical_bounded lo hi (radius_pos j)
    (profile_truncation : ViscousWalk.Profile cutoffProfile)
    (smooth_rate γ (radius_pos j) profile_smooth profile_zero) (h.smooth j) d (h.bounded j)
  have eq (j) : EqOn (fun t => (V j t).val) (fun t => (U j t).val) (Icc 0 T) :=
    z j T _ (a j).pde (congrArg PDF.val (i j))
  refine ⟨U,G,e,u,?_,q,w,fun φ r => (l φ r).congr (Eventually.of_forall fun j t ht => ?_)⟩
  · intro j
    refine ⟨(a j).cut,radius_pos j,(u j).classical T,
      (u j).rhs.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl),?_,?_⟩
    · intro t ht x
      rw [← show (V j t).val = (U j t).val from eq j ht]
      exact (a j).pos t ht x
    rw [e]
    exact h.moment j
  dsimp only
  rw [PDF.expect,PDF.expect,show (V j t).val = (U j t).val from eq j ht]

/-- The regularization proof of the entropy inequality in the full
parameter range, using the approximants on the left of the weak limit
also in the lower semicontinuity estimate for the dissipation. -/
theorem classical_entropy_limit (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (Q : ℕ → PDF (Config n)) (U : ℕ → ℝ → PDF (Config n))
      (G : ℝ → PDF (Config n)) (D : ℝ → Fin n → Fin n → Config n → Vec),
      Restart.Prepared P M Q ∧ (∀ j, U j 0 = Q j) ∧
      (∀ j, Enhanced γ (radius j) cutoffProfile (fun t => (U j t).val)) ∧
      (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ t ∈ Icc 0 T, Balance γ cutoffProfile U t) ∧
      UniqueIntegrated (landauMaster γ n) T P G ∧
      (∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T)) ∧
      (∀ᵐ r ∂volume.restrict (Ioc 0 T), Root.ProjectedRoot γ (G r) (D r)) ∧
      IntegrableOn (fun r => ∫ x, Root.cartesian γ (D r) x) (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, (∫ r in Ioc 0 t, ∫ x, Root.cartesian γ (D r) x) = dissipation γ G t ∧
        dissipation γ G t ≤ liminf (Barrier.Entropy.total γ cutoffProfile U t) subnet) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
        (G t).entropy + (∫ r in Ioc s t, ∫ x, Root.cartesian γ (D r) x) ≤ (G s).entropy := by
  obtain ⟨Q,h⟩ := Restart.prepare ip m b
  obtain ⟨U,G,e,u,a,c,w,l⟩ := h.classical_limit lo hi p.le m b
  have z := w.unique_master lo hi p
  obtain ⟨D,f,g,r,v⟩ := z.projected_dissipation (classical_solvability lo hi _ _) lo hi ip p
  refine ⟨Q,U,G,D,h,e,u,a,fun _ ht => balance_of_flows a ht,z,l,f,g,fun t ht => ⟨r t ht,?_⟩,v⟩
  have k (j x) : U j 0 x ≤ Restart.cap n M := by rw [e]; exact h.bounded j x
  have y : Tendsto (fun j => ∫ x, energy x ∂(U j 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(G 0).prob)) := by
    simp_rw [e,w.initial]
    exact h.moment_limit.mono_left subnet_le
  have j : Tendsto (fun i => (U i 0).entropy) subnet (𝓝 (G 0).entropy) := by
    simp_rw [e,PDF.same_entropy w.initial]
    exact h.entropy_limit.mono_left subnet_le
  exact (entropy_inequality a w ht (Restart.cap_ge n m).1 k (c _ ht)
    (by rw [w.initial]; exact ip) y l j).2.2.1

end KacLandau.Appendix
end

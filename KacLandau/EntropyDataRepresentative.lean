import KacLandau.EntropyDataTensor

/-!
# A bounded representative of the limiting law

A uniform pointwise cap passes to the limit on every time slice in the
almost everywhere sense. Changing the representative on a spatial null
set gives the pointwise cap required by the entropy tests. At time zero
the representative is exactly the given tensor product.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier Barrier.Entropy

variable {n : ℕ} {T γ M : ℝ} {P : PDF Velocity} {Q : ℕ → PDF Velocity}

theorem bounded_representative (R : PDF (Config n)) (m : 1 ≤ M) (a : ∀ᵐ x, R x ≤ M) :
    ∃ S : PDF (Config n), S.prob = R.prob ∧ ∀ x, S x ≤ M := by
  let f (x : Config n) := min (R x) M
  have e : R.val =ᵐ[volume] f := a.mono fun _ h => (min_eq_left h).symm
  let S : PDF (Config n) :=
    ⟨f,R.meas.min measurable_const,fun x => le_min (R.nonneg x) (zero_le_one.trans m),
      R.int.congr e,(integral_congr_ae e).symm.trans R.mass⟩
  exact ⟨S,withDensity_congr_ae (e.symm.mono fun _ h => congrArg ENNReal.ofReal h),
    fun _ => min_le_right _ _⟩

theorem limit_cap {G : ℝ → PDF (Config n)} {U : ℕ → ℝ → PDF (Config n)}
    {χ : ℝ → ℝ} (u : ∀ j, Flow γ (radius j) χ T (U j))
    (m : 1 ≤ M) (b : ∀ j x, U j 0 x ≤ M)
    (l : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∀ᵐ x, G t x ≤ M := by
  apply PDF.test_cap m
  intro φ d k
  have i := d.continuous.integrable_of_hasCompactSupport k (μ := volume)
  refine le_of_tendsto ((l φ i).tendsto_at ht) (.of_forall fun j => ?_)
  have h : ∀ᵐ x, U j t x ≤ M := ae_of_all _ fun x => by
    simpa only [one_mul] using (u j).pde.signed_le (σ := 1) (B := M)
      (radius_pos _).le (fun r => ((u j).cut.unit r).1) (fun y => by simpa using b j y) ht x
  have p := zero_lt_one.trans_le m
  obtain ⟨s⟩ := Scheme.Start.exists_of_cap p h
  rw [s.expect]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pair_le i s.test)) p.le

theorem Prepared.bounded_limit (h : Prepared P M Q)
    (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M)
    (sol : ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) :
    ∃ (U : ℕ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ j, U j 0 = (Q j).tensor n) ∧ (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      G 0 = P.tensor n ∧ (∀ t ∈ Ioc 0 T, ∀ x, G t x ≤ (initialCap M)^n) ∧
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨U,R,e,u,_,w,l⟩ := h.toInitialApproximation.joint_limit m b sol lo hi p
  have z : 1 ≤ (initialCap M)^n :=
    one_le_pow₀ (by unfold initialCap; linarith [Equilibrium.cap_one])
  have q (j x) : U j 0 x ≤ (initialCap M)^n := by rw [e]; exact h.tensor_cap j n x
  have k (s : ℝ) : ∃ S : PDF (Config n), S.prob = (R s).prob ∧ (s = 0 → S = P.tensor n) ∧
      (s ∈ Ioc 0 T → ∀ x, S x ≤ (initialCap M)^n) := by
    by_cases a : s = 0
    · subst s
      exact ⟨_,w.initial.symm,fun _ => rfl,fun hs => (lt_irrefl _ hs.1).elim⟩
    by_cases y : s ∈ Ioc 0 T
    · obtain ⟨S,r,d⟩ := bounded_representative (R s) z
        (limit_cap u z q l (Ioc_subset_Icc_self y))
      exact ⟨S,r,fun v => (a v).elim,fun _ => d⟩
    exact ⟨R s,rfl,fun v => (a v).elim,fun v => (y v).elim⟩
  choose G r v d using k
  refine ⟨U,G,e,u,v 0 rfl,d,⟨(r 0).trans w.initial,?_,?_⟩,?_⟩
  · refine ⟨(initialCap M)^n,?_⟩
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ae_of_all _ (d s hs)
  · intro φ a c
    simp_rw [r]
    exact w.equation φ a c
  intro φ i
  simp_rw [r]
  exact l φ i

end KacLandau.Appendix
end

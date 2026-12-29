import KacLandau.EntropyRootInterval

/-!
# The Cartesian entropy inequality on every time interval

For the unique integrated solution, restart at the left endpoint
and use the variational cost bound on each subinterval. A single
family of projected weak gradients represents the dissipation on all
these intervals. The proof applies also to correlated initial laws.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau
open Barrier Barrier.Entropy

variable {n : ℕ} {γ T s t M : ℝ} {P : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem Appendix.cut : Cut Appendix.cutoffProfile :=
  ⟨Appendix.profile_truncation,Appendix.profile_smooth.continuous,
    fun r l _ => Appendix.profile_zero r l⟩

theorem Appendix.projected_family (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ T) (c : PairContinuous T G)
    (b : ∀ t ∈ Icc 0 T, BddAbove (⋃ k, costs γ G t k)) :
    ∃ Q : ℝ → Fin n → Fin n → Config n → Vec,
      (∀ᵐ r ∂volume.restrict (Ioc 0 T), Root.ProjectedRoot γ (G r) (Q r)) ∧
      IntegrableOn (fun r => ∫ x, Root.cartesian γ (Q r) x) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ r in Ioc 0 t, ∫ x, Root.cartesian γ (Q r) x) = dissipation γ G t := by
  obtain ⟨v,h,i,e⟩ := scores_on_interval Appendix.cut c p b
  obtain ⟨D,w,j,a⟩ := Root.root_from_score lo hi p c v h i e
  let Q (r) := Root.projected (D r)
  have r : (fun s => ∫ x, Root.cartesian γ (Q s) x) =ᵐ[volume.restrict (Ioc 0 T)]
      fun s => Root.production γ (D s) := w.mono fun _ hs => (Root.cartesian_eq hs).2
  refine ⟨Q,w.mono (fun _ hs => Root.projected_root hs),j.congr r.symm,fun t ht => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) r)]
  exact a t ht

theorem Appendix.correlated_projected_solution (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T)
    (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (F : ℝ → PDF (Config n)) (Q : ℝ → Fin n → Fin n → Config n → Vec),
      IntegratedWeak (landauMaster γ n) T P F ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), Root.ProjectedRoot γ (F s) (Q s)) ∧
      IntegrableOn (fun s => ∫ x, Root.cartesian γ (Q s) x) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, ∫ x, Root.cartesian γ (Q s) x) = dissipation γ F t ∧
        (F t).entropy + (∫ s in Ioc 0 t, ∫ x, Root.cartesian γ (Q s) x) ≤ P.entropy := by
  obtain ⟨F,a,c,h⟩ := correlated_entropy sol lo hi p ip m b
  obtain ⟨Q,w,i,e⟩ := projected_family lo hi p c (γ := γ)
    (fun t ht => ⟨_,(h t ht).1.1⟩)
  exact ⟨F,Q,a,w,i,fun t ht => ⟨e t ht,by rw [e t ht]; exact (h t ht).2⟩⟩

namespace UniqueIntegrated

variable (a : UniqueIntegrated (landauMaster γ n) T P G)
  (sol : Appendix.ClassicalSolvability γ (T+1) n) (lo : -3 ≤ γ) (hi : γ ≤ 1)
  (ip : Integrable energy P.prob)
include a sol lo hi ip

theorem cost_bound (ht : t ∈ Icc 0 T) : BddAbove (⋃ k, costs γ G t k) := by
  refine ⟨(G 0).entropy - (G t).entropy,fun y hy => ?_⟩
  obtain ⟨k,u,h,rfl⟩ := mem_iUnion.mp hy
  exact le_sub_iff_add_le'.mpr (Appendix.interval_cost a sol lo hi ip
    ⟨le_rfl,ht.1.trans ht.2⟩ ht (show Step γ k u from h))

theorem entropy_with_dissipation (p : 0 < T) :
    AntitoneOn (fun r => (G r).entropy + dissipation γ G r) (Icc 0 T) := by
  obtain ⟨_,m,b⟩ := a.cap p
  have c : PairContinuous T G := fun φ i =>
    weak_pairing (fun _ d k => a.cont d k) m b i
  intro s hs t ht hst
  change (G t).entropy + dissipation γ G t ≤ (G s).entropy + dissipation γ G s
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨0,mem_iUnion.mpr ⟨0,zero_cost⟩⟩ ?_
  intro y hy
  obtain ⟨k,u,h,rfl⟩ := mem_iUnion.mp hy
  have q : Step γ k u := h
  have z := Appendix.interval_cost a sol lo hi ip hs ⟨hst,ht.2⟩ q
  have e : action G s u ≤ dissipation γ G s :=
    le_csSup (a.cost_bound sol lo hi ip hs) (mem_iUnion.mpr ⟨k,u,q,rfl⟩)
  have j := q.integrable Appendix.cut c
  have i (a b : ℝ) (h : 0 ≤ a) (g : a ≤ b) (l : b ≤ T) :
      IntervalIntegrable (value G u) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le g).mpr (j.mono_set (Icc_subset_Icc h l))
  have v := intervalIntegral.integral_add_adjacent_intervals (i 0 s le_rfl hs.1 hs.2)
    (i s t hs.1 hst ht.2)
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le ht.1] at v
  unfold action at e ⊢
  linarith

/-- A single family of projected gradients works simultaneously for
every pair of endpoints. Uniqueness is used only for the original datum. -/
theorem projected_dissipation (p : 0 < T) :
    ∃ Q : ℝ → Fin n → Fin n → Config n → Vec,
      (∀ᵐ r ∂volume.restrict (Ioc 0 T), Root.ProjectedRoot γ (G r) (Q r)) ∧
      IntegrableOn (fun r => ∫ x, Root.cartesian γ (Q r) x) (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, (∫ r in Ioc 0 t, ∫ x, Root.cartesian γ (Q r) x) = dissipation γ G t) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
        (G t).entropy + (∫ r in Ioc s t, ∫ x, Root.cartesian γ (Q r) x) ≤ (G s).entropy := by
  obtain ⟨_,m,b⟩ := a.cap p
  have c : PairContinuous T G := fun φ i =>
    weak_pairing (fun _ d k => a.cont d k) m b i
  obtain ⟨Q,w,i,e⟩ := Appendix.projected_family lo hi p.le c
    (fun t ht => a.cost_bound sol lo hi ip ht)
  refine ⟨Q,w,i,e,fun s hs t ht => ?_⟩
  have ht' := show t ∈ Icc 0 T from ⟨hs.1.trans ht.1,ht.2⟩
  have d : (G t).entropy + dissipation γ G t ≤ (G s).entropy + dissipation γ G s :=
    a.entropy_with_dissipation sol lo hi ip p hs ht' ht.1
  rw [← e s hs,← e t ht'] at d
  have y := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      (i.mono_set (Ioc_subset_Ioc_right hs.2)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (i.mono_set (Ioc_subset_Ioc hs.1 ht.2)))
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht'.1] at y
  linarith

end UniqueIntegrated
end KacLandau
end

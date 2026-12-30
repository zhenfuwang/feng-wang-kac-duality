import KacLandau.AppendixNextRemoval

/-!
# The entropy inequality for every bounded integrated solution

For each pair of endpoints we restart the bounded equation and translate
the simple test fields. Taking the supremum recovers the action. The
existing score and square-root chain rules identify the Cartesian
projected weak gradients for all endpoint pairs at once.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau
open Barrier Barrier.Entropy

variable {n k : ℕ} {γ T s t M : ℝ} {P : PDF (Config n)} {G : ℝ → PDF (Config n)}

namespace IntegratedWeak

theorem interval_cost (a : IntegratedWeak (landauMaster γ n) T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (ip : Integrable energy P.prob) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    {u : ℝ → Config n → ℝ} (h : Step γ k u) :
    (G t).entropy + (∫ r in Ioc s t, value G u r) ≤ (G s).entropy := by
  rcases ht.1.eq_or_lt with e|e
  · simp [← e]
  have z := e.trans_le ht.2
  obtain ⟨_,_,b⟩ := a.cap (hs.1.trans_lt z)
  have r := (a.momentum_energy hs ip).2.1
  obtain ⟨F,w⟩ := Appendix.well_posed lo hi (sub_pos.mpr z) (b s hs)
  have eq (v : ℝ) (hv : v ∈ Icc s T) :=
    (a.unique_master lo hi (hs.1.trans_lt z)).restart ⟨hs.1,z⟩ w.toIntegratedWeak hv
  have q : (∫ y in Ioc s t, value G u y) = action F (t-s) (fun y => u (y+s)) := by
    let B := value F (fun y => u (y+s))
    have j : (∫ y in Ioc s t, value G u y) = ∫ y in Ioc s t, B (y-s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      simp only [B,value,eq v ⟨hv.1.le,hv.2.trans ht.2⟩,sub_add_cancel]
    rw [j,← intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_comp_sub_right,
      sub_self,intervalIntegral.integral_of_le (sub_nonneg.mpr ht.1)]
    rfl

  rw [q,← PDF.same_entropy (eq t ht)]
  exact Root.Uniqueness.initial_cost w.toIntegratedWeak lo hi (sub_pos.mpr z) r
    (Appendix.shift_step h s) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩

variable (a : IntegratedWeak (landauMaster γ n) T P G)
  (lo : -3 ≤ γ) (hi : γ ≤ 1)
  (ip : Integrable energy P.prob)
include a lo hi ip

theorem cost_bound (ht : t ∈ Icc 0 T) : BddAbove (⋃ k, costs γ G t k) := by
  refine ⟨(G 0).entropy - (G t).entropy,fun y hy => ?_⟩
  obtain ⟨k,u,h,rfl⟩ := mem_iUnion.mp hy
  exact le_sub_iff_add_le'.mpr (a.interval_cost lo hi ip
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
  have z := a.interval_cost lo hi ip hs ⟨hst,ht.2⟩ q
  have e : action G s u ≤ dissipation γ G s :=
    le_csSup (a.cost_bound lo hi ip hs) (mem_iUnion.mpr ⟨k,u,q,rfl⟩)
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
every pair of endpoints. No auxiliary parabolic solvability assumption is required. -/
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
    (fun t ht => a.cost_bound lo hi ip ht)
  refine ⟨Q,w,i,e,fun s hs t ht => ?_⟩
  have ht' := show t ∈ Icc 0 T from ⟨hs.1.trans ht.1,ht.2⟩
  have d : (G t).entropy + dissipation γ G t ≤ (G s).entropy + dissipation γ G s :=
    a.entropy_with_dissipation lo hi ip p hs ht' ht.1
  rw [← e s hs,← e t ht'] at d
  have y := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      (i.mono_set (Ioc_subset_Ioc_right hs.2)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (i.mono_set (Ioc_subset_Ioc hs.1 ht.2)))
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht'.1] at y
  linarith

end IntegratedWeak
end KacLandau
end

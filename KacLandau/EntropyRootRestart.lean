import KacLandau.EntropyRootJensen

/-!
# Restarting the integrated Cauchy problem at a deterministic time

Uniqueness is required only for the original datum on the original
interval. A solution started at an intermediate time can be spliced
into that interval and therefore has prescribed marginals.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {L : Generator X} {P : PDF X} {F G : ℝ → PDF X} {T s t : ℝ}

def restartCurve (s : ℝ) (F G : ℝ → PDF X) (t : ℝ) := if t ≤ s then F t else G (t-s)

set_option maxHeartbeats 500000 in
theorem IntegratedWeak.splice (a : IntegratedWeak L T P F)
    (hs : s ∈ Ico 0 T) (b : IntegratedWeak L (T-s) (F s) G) :
    IntegratedWeak L T P (KacLandau.restartCurve s F G) := by
  have p := hs.1.trans_lt hs.2
  have q := sub_pos.mpr hs.2
  refine ⟨by simp only [KacLandau.restartCurve,ite_eq_left hs.1,a.initial],?_,?_⟩
  · obtain ⟨M,_,u⟩ := a.cap p
    obtain ⟨N,_,v⟩ := b.cap q
    refine ⟨max M N,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    unfold KacLandau.restartCurve
    split
    · exact (u r hr).mono fun _ hx => hx.trans (le_max_left _ _)
    rename_i h
    exact (v _ ⟨sub_nonneg.mpr (le_of_not_ge h),show r-s ≤ T-s by linarith [hr.2]⟩).mono fun _ hx => hx.trans (le_max_right _ _)
  intro φ d k
  obtain ⟨i,e⟩ := a.equation φ d k
  obtain ⟨j,f⟩ := b.equation φ d k
  let H (r) := ∫ x, L φ x ∂(KacLandau.restartCurve s F G r).prob
  let A (r) := ∫ x, L φ x ∂(F r).prob
  let B (r) := ∫ x, L φ x ∂(G r).prob
  have u (r : ℝ) (z : r ∈ Icc 0 s) : EqOn A H (uIoc 0 r) := by
    rw [uIoc_of_le z.1]
    intro y hy
    simp only [A,H,KacLandau.restartCurve,ite_eq_left (hy.2.trans z.2)]
  have v (r : ℝ) (z : r ∈ Icc s T) : EqOn (fun y => B (y-s)) H (uIoc s r) := by
    rw [uIoc_of_le z.1]
    intro y hy
    simp only [B,H,KacLandau.restartCurve,ite_eq_right hy.1.not_ge]
  have r₁ := IntervalIntegrable.congr (u s ⟨hs.1,le_rfl⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (i.mono_set (Icc_subset_Icc_right hs.2.le)))
  have r₂ (r) (z : r ∈ Icc s T) : IntervalIntegrable H volume s r := by
    have h := ((intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr z.1)).mpr
      (j.mono_set (Icc_subset_Icc_right (show r-s ≤ T-s by linarith [z.2])))).comp_sub_right s
    apply IntervalIntegrable.congr (v r z)
    simpa only [zero_add,sub_add_cancel] using h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le p.le).mp
    (r₁.trans (r₂ T ⟨hs.2.le,le_rfl⟩)),?_⟩
  intro r hr
  change _ = _ + ∫ y in Ioc 0 r, H y
  rw [← intervalIntegral.integral_of_le hr.1]
  by_cases y : r ≤ s
  · rw [← intervalIntegral.integral_congr_ae (.of_forall fun _ h => u r ⟨hr.1,y⟩ h),
      intervalIntegral.integral_of_le hr.1]
    simpa only [KacLandau.restartCurve,ite_eq_left y] using e r hr
  have z : r ∈ Icc s T := ⟨le_of_not_ge y,hr.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals r₁ (r₂ r z),
    ← intervalIntegral.integral_congr_ae (.of_forall fun _ h => u s ⟨hs.1,le_rfl⟩ h),
    ← intervalIntegral.integral_congr_ae (.of_forall fun _ h => v r z h),
    intervalIntegral.integral_comp_sub_right,sub_self,intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le (sub_nonneg.mpr z.1),← add_assoc]
  simp only [A,B,KacLandau.restartCurve,ite_eq_right y]
  rw [← e s ⟨hs.1,hs.2.le⟩]
  exact f _ ⟨sub_nonneg.mpr z.1,show r-s ≤ T-s by linarith [z.2]⟩

theorem UniqueIntegrated.restart (a : UniqueIntegrated L T P F)
    (hs : s ∈ Ico 0 T) (b : IntegratedWeak L (T-s) (F s) G) (ht : t ∈ Icc s T) :
    (G (t-s)).prob = (F t).prob := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,sub_self,b.initial]
  have i := a.toIntegratedWeak.splice hs b
  have e := i.eq a.toIntegratedWeak (hs.1.trans_lt hs.2) (a.unique _ i) ⟨hs.1.trans ht.1,ht.2⟩
  simpa only [KacLandau.restartCurve,ite_eq_right h.not_ge] using e

end KacLandau
end

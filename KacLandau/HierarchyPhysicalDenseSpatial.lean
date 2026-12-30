import KacLandau.HierarchyPhysicalDenseBound

/-! # The exchange charge on square-integrable levels for regular densities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness
variable {γ M L : ℝ} {P : PDF Velocity} {n : ℕ} {u w : Config (n+1) → ℝ}

theorem charge_cauchy {V W : Config n × Velocity → ℝ}
    {μ : Measure (Config n)} [IsProbabilityMeasure μ]
    (p : Spatial γ P.val) (s : Slice γ M L P) (m : Measurable V)
    (i : MemLp V 2 (μ.prod P.prob)) (j : MemLp W 2 (μ.prod P.prob)) :
    CauchySeq (fun k => ∫ z, -onSlot γ (shrink k) P V z * W z ∂μ.prod P.prob) := by
  have a (k) := slot_schur s (ε := shrink k) ⟨shrink_pos k,shrink_le k⟩ m i
  refine smooth_pairings (g := fun k z => -onSlot γ (shrink k) P V z) (fun k => (a k).1.neg)
    (B := price M L ^ 2 * ∫ z, V z ^ 2 ∂μ.prod P.prob)
    (fun k => by simpa only [neg_sq] using (a k).2) ?_ j
  intro q t d
  obtain ⟨B,c⟩ := t.exists_bound_of_continuous d.continuous
  refine (tested_limit s m i d.continuous.measurable
    (d.continuous.memLp_of_hasCompactSupport t)
    (B := B) (fun z => (Real.norm_eq_abs _).symm.le.trans (c z)) ?_).cauchySeq
  intro x
  have y : HasCompactSupport (fun v => q (x,v)) :=
    HasCompactSupport.intro (t.isCompact.image continuous_snd)
      (fun v hv => image_eq_zero_of_notMem_tsupport (fun hv' => hv ⟨(x,v),hv',rfl⟩))
  exact ⟨Trace.profile_compact (p.smooth.mul (d.comp (contDiff_const.prodMk contDiff_id)))
    y.mul_left,s.lo,s.hi⟩

theorem charge_tendsto_spatial (p : Spatial γ P.val)
    (s : Slice γ M L P) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (j : MemLp w 2 (law (n+1) P.prob)) :
    Tendsto (fun k => ∫ z, -onSlot γ (shrink k) P (split u) z * split w z
      ∂(law n P.prob).prod P.prob) atTop (𝓝 (bilinear γ P u w)) := by
  have r := split_mp P n
  obtain ⟨a,l⟩ := cauchySeq_tendsto_of_complete (charge_cauchy (V := split u) (W := split w) p s
    (m.comp r.measurable) (i.comp_measurePreserving r) (j.comp_measurePreserving r))
  have q : bilinear γ P u w = a := (l.mono_left subnet_le).limUnder_eq
  rwa [q]

end KacLandau.Hierarchy.Exchange.Physical
end

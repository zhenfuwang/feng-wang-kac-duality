import KacLandau.EntropyWeakScore

/-!
# Weak angular scores for a nonsmooth curve of densities

The countable subgraph argument and Fatou's lemma give a finite bound for
the spatial variational problem at almost every time. Hilbert duality gives
a weighted logarithmic derivative on each of these slices. We obtain the
exact time integral of its squared norm and the lower bound for every
other family of weak scores with integrable squared norm.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {χ : ℝ → ℝ} {γ t : ℝ} {G : ℝ → PDF (Config n)}

theorem Step.score_bound {u : ℝ → Config n → ℝ} (h : Step γ k u)
    {s : ℝ} {v : ScoreSpace (G s)} (a : WeakScore γ (G s) v) (c : Cut χ) :
    value G u s ≤ ‖v‖^2 := by
  induction h with
  | zero => simp [value]
  | fixed w => exact a.bound c w
  | split d hd _ _ ha hb =>
    by_cases e : s ∈ d
    · simpa only [value,piecewise_eq_of_mem d _ _ e] using ha
    simpa only [value,piecewise_eq_of_notMem d _ _ e] using hb

theorem minimal_score (c : Cut χ) (p : PairContinuous t G)
    {v : ∀ s, ScoreSpace (G s)}
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), WeakScore γ (G s) (v s))
    (i : IntegrableOn (fun s => ‖v s‖^2) (Ioc 0 t)) :
    dissipation γ G t ≤ ∫ s in Ioc 0 t, ‖v s‖^2 := by
  refine csSup_le ⟨0,mem_iUnion.mpr ⟨0,zero_cost⟩⟩ ?_
  intro y hy
  obtain ⟨k,u,h,rfl⟩ := mem_iUnion.mp hy
  have q : Step γ k u := h
  exact integral_mono_ae ((q.integrable c p).mono_set Ioc_subset_Icc_self) i
    (a.mono fun _ hx => q.score_bound hx c)

theorem score_envelope (c : Cut χ) (p : PairContinuous t G)
    (b : BddAbove (⋃ k, costs γ G t k)) :
    ∃ D : ℝ → ℝ, IntegrableOn D (Ioc 0 t) ∧
      (∫ s in Ioc 0 t, D s) ≤ dissipation γ G t ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∃ v : ScoreSpace (G s),
        ‖v‖^2 = D s ∧ WeakScore γ (G s) v ∧
          ∀ w, WeakScore γ (G s) w → D s ≤ ‖w‖^2 := by
  let B := dissipation γ G t
  have r : B ∈ upperBounds (⋃ k, costs γ G t k) :=
    (isLUB_csSup ⟨0,mem_iUnion.mpr ⟨0,zero_cost⟩⟩ b).1
  let z : Field n 0 := ⟨fun _ => 0,fun _ => contDiff_const,
    fun _ => by unfold HasCompactSupport; simp, fun _ _ h => by simp at h⟩
  obtain ⟨f,q⟩ := countable_values ⟨0,z⟩ (fixedValue γ G)
    (fun i => p _ (i.2.int γ c))
  choose k v h using finite_selection γ c p f
  let u (m) := value G (v m)
  have i (m) : IntegrableOn (u m) (Ioc 0 t) :=
    ((h m).2.1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have pn (m) : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] u m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((h m).2.2 s (Ioc_subset_Icc_self hs)).1
  have w (m) : (∫ s in Ioc 0 t, u m s) ≤ B :=
    r (mem_iUnion.mpr ⟨k m,v m,(h m).1,rfl⟩)
  let R (s : ℝ) := ⨆ j, ENNReal.ofReal (fixedValue γ G (f j) s)
  have mR : AEMeasurable R (volume.restrict (Ioc 0 t)) := by
    refine AEMeasurable.iSup fun j => AEMeasurable.ennreal_ofReal ?_
    exact ((p _ ((f j).2.int γ c)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.aemeasurable
  have bd : (∫⁻ s in Ioc 0 t, R s) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun m => (i m).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine iSup_le fun j => le_liminf_of_le (h := ?_)
      filter_upwards [eventually_gt_atTop j] with m hm
      exact ENNReal.ofReal_le_ofReal (((h m).2.2 s (Ioc_subset_Icc_self hs)).2 j hm)
    refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun m => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (i m) (pn m)]
    exact ENNReal.ofReal_le_ofReal (w m)
  have d := (bd.trans_lt ENNReal.ofReal_lt_top).ne
  have y := ae_lt_top' mR d
  refine ⟨_,integrable_toReal_of_lintegral_ne_top mR d,?_,?_⟩
  · rw [integral_toReal mR y]
    exact (ENNReal.le_ofReal_iff_toReal_le d (show 0 ≤ B from
      r (mem_iUnion.mpr ⟨0,zero_cost⟩))).mp bd
  filter_upwards [y,ae_restrict_mem measurableSet_Ioc] with s hs hst
  have ub (l : ℕ) (v : Field n l) : (∫ x, v.cost γ x ∂(G s).prob) ≤ (R s).toReal := by
    by_contra! bad
    obtain ⟨j,hj⟩ := q s (Ioc_subset_Icc_self hst) (R s).toReal ⟨l,v⟩ bad
    exact hj.not_ge ((ENNReal.ofReal_le_iff_le_toReal hs.ne).mp
      (le_iSup (fun j => ENNReal.ofReal (fixedValue γ G (f j) s)) j))

  obtain ⟨z,hz,sc⟩ := weakScore_exists c ub
  have best (w) (hw : WeakScore γ (G s) w) : (R s).toReal ≤ ‖w‖^2 := by
    apply (ENNReal.le_ofReal_iff_toReal_le hs.ne (sq_nonneg _)).mp
    exact iSup_le fun j => ENNReal.ofReal_le_ofReal (hw.bound c (f j).2)
  exact ⟨z,le_antisymm hz (best z sc),sc,best⟩

theorem weak_scores (c : Cut χ) (p : PairContinuous t G)
    (b : BddAbove (⋃ k, costs γ G t k)) :
    ∃ v : ∀ s, ScoreSpace (G s),
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), WeakScore γ (G s) (v s)) ∧
      IntegrableOn (fun s => ‖v s‖^2) (Ioc 0 t) ∧
      (∫ s in Ioc 0 t, ‖v s‖^2) = dissipation γ G t ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ w, WeakScore γ (G s) w → ‖v s‖^2 ≤ ‖w‖^2 := by
  classical
  obtain ⟨D,i,e,a⟩ := score_envelope c p b
  let Good (s : ℝ) := ∃ v : ScoreSpace (G s), ‖v‖^2 = D s ∧ WeakScore γ (G s) v ∧
    ∀ w, WeakScore γ (G s) w → D s ≤ ‖w‖^2
  let v (s) := if h : Good s then Classical.choose h else (0 : ScoreSpace (G s))
  have w : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖v s‖^2 = D s ∧ WeakScore γ (G s) (v s) ∧
      ∀ w, WeakScore γ (G s) w → D s ≤ ‖w‖^2 := by
    filter_upwards [a] with s hs
    unfold v
    rw [dite_eq_left (show Good s from hs)]
    exact Classical.choose_spec hs
  have r : (fun s => ‖v s‖^2) =ᵐ[volume.restrict (Ioc 0 t)] D := w.mono fun _ hs => hs.1
  have j := i.congr r.symm
  have z := w.mono fun _ hs => hs.2.1
  exact ⟨v,z,j,le_antisymm ((integral_congr_ae r).le.trans e) (minimal_score c p z j),
    w.mono fun _ hs _ h => hs.1.le.trans (hs.2.2 _ h)⟩

end KacLandau.Barrier.Entropy
end

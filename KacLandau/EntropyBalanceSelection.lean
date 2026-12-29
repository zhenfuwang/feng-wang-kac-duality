import KacLandau.EntropyBalanceDual

/-!
# Countable selection of the dual fields in time

View each continuous field value as a function of time. The union of the
strict subgraphs has a countable subcover. Finite maxima of this countable
family are realized by the admissible measurable partitions in time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ t : ℝ} {χ : ℝ → ℝ} {G : ℝ → PDF (Config n)}

theorem countable_values {ι : Type} (i₀ : ι) (f : ι → ℝ → ℝ)
    (c : ∀ i, ContinuousOn (f i) (Icc 0 t)) :
    ∃ v : ℕ → ι, ∀ s ∈ Icc 0 t, ∀ r : ℝ, ∀ i, r < f i s → ∃ j, r < f (v j) s := by
  let U (i : ι) := {z : (Icc 0 t) × ℝ | z.2 < f i z.1}
  have u (i) : IsOpen (U i) :=
    isOpen_lt continuous_snd ((c i).domRestrict.comp continuous_fst)
  obtain ⟨S,b,e⟩ := TopologicalSpace.isOpen_iUnion_countable U u
  obtain ⟨v,hv⟩ := (b.insert i₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨v,fun s hs r i h => ?_⟩
  have z : (⟨s,hs⟩,r) ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i,h⟩
  rw [← e] at z
  obtain ⟨a,ha,qa⟩ := mem_iUnion₂.mp z
  obtain ⟨j,rfl⟩ := show a ∈ range v from hv ▸ mem_insert_of_mem i₀ ha
  exact ⟨j,qa⟩

theorem Step.fisher_bound {u : ℝ → Config n → ℝ} (h : Step γ k u) (c : Cut χ)
    {s : ℝ} (a : SmoothLaw γ (G s)) : value G u s ≤ fisher γ (G s) := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  obtain ⟨r,q⟩ := a.truncated c m
  exact (h.le c hm r s).trans q

def fixedValue (γ : ℝ) (G : ℝ → PDF (Config n)) (v : Σ k, Field n k) (s : ℝ) :=
  ∫ x, v.2.cost γ x ∂(G s).prob

theorem finite_selection (γ : ℝ) (c : Cut χ) (p : PairContinuous t G)
    (v : ℕ → Σ k, Field n k) (m : ℕ) :
    ∃ k u, Step γ k u ∧ ContinuousOn (value G u) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, 0 ≤ value G u s ∧ ∀ j < m, fixedValue γ G (v j) s ≤ value G u s := by
  classical
  induction m with
  | zero =>
    refine ⟨0,fun _ _ => 0,.zero,p _ (by simp),fun s _ => ?_⟩
    simp [value]
  | succ m ih =>
    obtain ⟨k,u,hu,a,b⟩ := ih
    let w : ℝ → Config n → ℝ := fun _ => (v m).2.cost γ
    have hw : Step γ (v m).1 w := .fixed (v m).2
    have d : ContinuousOn (value G w) (Icc 0 t) := p _ ((v m).2.int γ c)
    let S := {s | s ∈ Icc 0 t ∧ value G u s ≤ value G w s}
    have e : MeasurableSet S := (isClosed_Icc.isClosed_le a d).measurableSet
    have z : EqOn (value G (S.piecewise w u)) (fun s => max (value G u s) (value G w s))
        (Icc 0 t) := by
      intro s hs
      dsimp only
      by_cases h : value G u s ≤ value G w s
      · rw [max_eq_right h,value,piecewise_eq_of_mem _ _ _ (show s ∈ S from ⟨hs,h⟩)]
        rfl
      rw [max_eq_left (le_of_not_ge h),value,
        piecewise_eq_of_notMem _ _ _ (show s ∉ S from fun hs => h hs.2)]
      rfl
    refine ⟨max k (v m).1,_,.split S e (hw.increase (le_max_right _ _))
      (hu.increase (le_max_left _ _)),(a.sup d).congr z,fun s hs => ?_⟩
    rw [z hs]
    refine ⟨(b s hs).1.trans (le_max_left _ _),fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|r
    · exact le_max_right _ _
    exact ((b s hs).2 j r).trans (le_max_left _ _)

theorem select_fields (γ : ℝ) (c : Cut χ) (p : PairContinuous t G) :
    ∃ v : ℕ → ℝ → Config n → ℝ, (∀ m, ∃ k, Step γ k (v m)) ∧
    ∀ s ∈ Icc 0 t, SmoothLaw γ (G s) →
      (∀ m, 0 ≤ value G (v m) s) ∧
      Tendsto (fun m => value G (v m) s) atTop (𝓝 (fisher γ (G s))) := by
  let z : Field n 0 := ⟨fun _ => 0,fun _ => contDiff_const,
    fun _ => by unfold HasCompactSupport; simp, fun _ _ h => by simp at h⟩
  obtain ⟨f,q⟩ := countable_values ⟨0,z⟩ (fixedValue γ G)
    (fun i => p _ (i.2.int γ c))
  choose k v h using finite_selection γ c p f
  refine ⟨v,fun m => ⟨k m,(h m).1⟩,fun s hs a =>
    ⟨fun m => ((h m).2.2 s hs).1,tendsto_order.mpr ⟨?_,?_⟩⟩⟩
  · intro r hr
    obtain ⟨l,hl⟩ := ((recovery_limit a c).eventually (lt_mem_nhds hr)).exists
    obtain ⟨j,hj⟩ := q s hs r ⟨l,recovery a.toSmoothPositive l⟩ hl
    filter_upwards [eventually_gt_atTop j] with m hm
    exact hj.trans_le (((h m).2.2 s hs).2 j hm)
  intro r hr
  exact Eventually.of_forall fun m => ((h m).1.fisher_bound c a).trans_lt hr

end KacLandau.Barrier.Entropy
end

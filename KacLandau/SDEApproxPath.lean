import KacLandau.SDEApproxMartingale
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# A limiting process on the Borel space of all trajectories

The topology is pointwise convergence. Tightness in that topology follows
from pathwise conservation of the initial energy. No continuity in time
is inferred from compactness in the product topology.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

def Trajectory (n : ℕ) := ℝ → Config n

instance (n : ℕ) : TopologicalSpace (Trajectory n) :=
  inferInstanceAs (TopologicalSpace (ℝ → Config n))
instance (n : ℕ) : T2Space (Trajectory n) :=
  inferInstanceAs (T2Space (ℝ → Config n))
instance (n : ℕ) : MeasurableSpace (Trajectory n) := borel _
instance (n : ℕ) : BorelSpace (Trajectory n) := ⟨rfl⟩

variable {n : ℕ} (P : PDF Velocity) (γ : ℝ)

def eval (t : ℝ) (r : Trajectory n) := r t

theorem eval_cont (t : ℝ) : Continuous (eval (n := n) t) :=
  continuous_apply t

def trajectory (γ : ℝ) (m : ℕ) (r : Sample n) : Trajectory n :=
  fun t => process γ m t r

theorem trajectory_meas (m : ℕ) : Measurable (trajectory (n := n) γ m) := by
  let embed (v : ℕ → Config n) : Trajectory n := fun t => v ((schedule n).count m t)
  have c : Continuous embed := continuous_pi fun _ => continuous_apply _
  exact c.measurable.comp (Measurable.of_eval fun k => state_meas γ m k)

def pathLaw (n : ℕ) (P : PDF Velocity) (γ : ℝ) (m : ℕ) :
    ProbabilityMeasure (Trajectory n) :=
  ⟨(space n P).map (trajectory γ m),
    (Measure.isProbabilityMeasure_map_iff (trajectory_meas γ m).aemeasurable).mpr inferInstance⟩

theorem compact_paths (n : ℕ) :
    IsCompact (closure (range (pathLaw n P γ))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε he
  obtain ⟨C,_,hc,b⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top (P.tensor n).prob _) he.ne'
  obtain ⟨R,hR⟩ := (hc.image energy_cont).bddAbove
  let K : Set (Trajectory n) := Set.pi univ (fun _ => shell n R)
  have h : IsCompact K := isCompact_univ_pi fun _ => shell_compact n R
  refine ⟨K,h,?_⟩
  rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
  change (space n P).map (trajectory γ m) Kᶜ ≤ ε
  rw [Measure.map_apply (trajectory_meas γ m) h.measurableSet.compl]
  have v : MeasurePreserving Prod.fst (space n P) (P.tensor n).prob := measurePreserving_fst
  refine le_trans ?_ b.le
  rw [← v.measure_preimage (MeasurableSet.univ.diff hc.measurableSet).nullMeasurableSet]
  refine measure_mono fun r hr => ⟨mem_univ _,?_⟩
  intro e
  apply hr
  intro t _
  change energy (process γ m t r) ≤ R
  rw [(process_invariants γ m t r).2]
  exact hR (mem_image_of_mem _ e)

theorem path_limit (n : ℕ) :
    ∃ Q : ProbabilityMeasure (Trajectory n), Tendsto (pathLaw n P γ) subnet (𝓝 Q) := by
  obtain ⟨Q,_,l⟩ := (compact_paths P γ n).ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map (pathLaw n P γ))
    (show ∀ᶠ m in subnet, pathLaw n P γ m ∈ closure (range (pathLaw n P γ)) from
      .of_forall fun m => subset_closure (mem_range_self m))
  exact ⟨Q,l⟩

end KacLandau.SDE.Approx
end

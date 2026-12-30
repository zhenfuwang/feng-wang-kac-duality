import KacLandau.HierarchyPhysicalProbeBounds

/-! # Square-integrable probes on the full time interval -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

theorem test_lp (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) (T : ℝ) (k n : ℕ) :
    MemLp (densityTest f k s b) 2 (space n T) := by
  apply on_shell (k := k) hs (measurable_test (h.reference mom).toRegular k n s b) _ _
    (fun t _ x => global_bound h hs sb k (t,x))
  · intro t ht x
    simp [densityTest,ramp_zero sb ht]
  intro t x hx
  simp [densityTest,image_eq_zero_of_notMem_tsupport hx]

theorem time_lp (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) (T : ℝ) (k n : ℕ) :
    MemLp (densityTime f a k s b) 2 (space n T) := by
  obtain ⟨C,c⟩ := time_bound h mom hs sb T k n
  refine on_shell (k := k) hs (measurable_time (h.reference mom).toRegular k n s b) ?_ ?_ c
  · intro t ht x
    simp [densityTime,ramp_zero sb ht,window_zero ht]
  intro t x hx
  simp [densityTime,image_eq_zero_of_notMem_tsupport hx]

theorem first_lp (h : Regular f a) (hs : 0 < s) (sb : s < b) (T : ℝ) (k : ℕ) (u : Config n) :
    MemLp (probeDir u (densityTest f k s b)) 2 (space n T) := by
  obtain ⟨C,c⟩ := first_bound h hs sb T k u
  have d := (measurable_test h k n s b).directional
    (fun t _ => (test_smooth h hs sb k n t).differentiable (by decide)) u
  refine on_shell (k := k) hs d ?_ ?_ c
  · intro t ht x
    rw [test_early sb ht f k n]
    unfold dir
    simp
  intro t x hx
  have w := mt (@test_support n f k s b t x) hx
  have z : fderiv ℝ (fun y => densityTest f k s b (t,y)) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun m => w (tsupport_fderiv_subset ℝ m))
  simp [dir,z]

theorem second_lp (h : Regular f a) (hs : 0 < s) (sb : s < b) (T : ℝ) (k : ℕ)
    (u v : Config n) :
    MemLp (probeDir u (probeDir v (densityTest f k s b))) 2 (space n T) := by
  obtain ⟨C,c⟩ := second_bound h hs sb T k u v
  have d := (measurable_test h k n s b).directional
    (fun t _ => (test_smooth h hs sb k n t).differentiable (by decide)) v
  refine on_shell (k := k) hs (d.directional
    (fun t _ => (dir_d _ (test_smooth h hs sb k n t)).differentiable (by decide)) u) ?_ ?_ c
  · intro t ht x
    rw [test_early sb ht f k n]
    unfold dir
    simp
  intro t x hx
  have w := mt (@test_support n f k s b t x) hx
  have z : fderiv ℝ (fderiv ℝ (fun y => densityTest f k s b (t,y))) x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun m => w (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ m)))
  rw [dir_dir _ _ _ (test_smooth h hs sb k n t)]
  simp [dd,z]

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

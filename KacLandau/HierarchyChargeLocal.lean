import KacLandau.HierarchyChargeUniqueness
import KacLandau.HierarchyMollInterior

/-! # Spatial localization on a larger energy shell -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

theorem larger (n k : ℕ) :
    ∃ χ : Config n → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ tsupport (cutoff k), χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨M,h⟩ := (cutoff_compact (n := n) k).bddAbove_image
    (energy_smooth (n := n)).continuous.continuousOn
  obtain ⟨m,w⟩ := exists_nat_gt M
  refine ⟨shellCut m,shellCut_smooth _,shellCut_support _,fun x hx => ?_⟩
  have l : KacLandau.energy x < (m:ℝ) := lt_of_le_of_lt (h (mem_image_of_mem _ hx)) w
  filter_upwards [(energy_smooth.continuous.continuousAt (x := x)).eventually
    (gt_mem_nhds l)] with y hy
  refine (shellBump m).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (KacLandau.energy_nn _)]
  exact (show KacLandau.energy y < (m:ℝ) from hy).le.trans (le_add_of_nonneg_right zero_le_one)

def densityTest (f : Curve) (k : ℕ) (s b : ℝ) (z : ℝ × Config n) :=
  ramp s b z.1 * cutoff k z.2 * (f z.1).tensor n z.2

def densityTime (f : Curve) (a : ScalarField) (k : ℕ) (s b : ℝ) (z : ℝ × Config n) :=
  window s b z.1 * cutoff k z.2 * (f z.1).tensor n z.2 +
  ramp s b z.1 * cutoff k z.2 * tensorDot n (f z.1).val (a z.1) z.2

theorem active_support (f : Curve) (a : ScalarField) {z : ℝ × Config n} (l : s < b)
    (d : active (densityTest f k s b) (densityTime f a k s b) z) :
    s < z.1 ∧ z.2 ∈ tsupport (cutoff k) := by
  have e (p : (fun x => densityTest f k s b (z.1,x)) =ᶠ[𝓝 z.2] fun _ => 0)
      (q : densityTime f a k s b z = 0) : False :=
    d.elim (fun h => notMem_tsupport_iff_eventuallyEq.mpr p h) (fun h => h q)
  constructor
  · by_contra! h
    have u : ramp s b z.1 = 0 := by
      rw [ramp,max_eq_left (sub_nonpos.mpr h),min_eq_right (sub_nonneg.mpr l.le)]
    have y : window s b z.1 = 0 := indicator_of_notMem (fun a => h.not_gt a.1) _
    apply e <;> simp [densityTime,densityTest,u,y]
  · by_contra h
    refine e ?_ (by simp [densityTime,image_eq_zero_of_notMem_tsupport h])
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp [densityTest,hx]

theorem off_time (f : Curve) (a : ScalarField) (k : ℕ) (h : t ≤ s) (l : s < b)
    (H : Index n → Index n → ℝ → Config n → ℝ)
    (B : Index n → ℝ → Config n → ℝ) (x : Config n) :
    densityTest f k s b (t,x) = 0 ∧
    testDiv basisAt H B (densityTest f k s b) (t,x) = densityTime f a k s b (t,x) := by
  have u : ramp s b t = 0 := by
    rw [ramp,max_eq_left (sub_nonpos.mpr h),min_eq_right (sub_nonneg.mpr l.le)]
  have y : window s b t = 0 := indicator_of_notMem (fun a => h.not_gt a.1) _
  simp [testDiv,testFlux,probeDir,dir,densityTest,densityTime,u,y]

end KacLandau.Hierarchy.Exchange
end

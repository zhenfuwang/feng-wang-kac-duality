import KacLandau.HierarchyPhysicalProbeSpace

/-! # The moving tensor density is a valid second-order energy probe -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

open PhysicalProbe

/-- The time ramp removes any need to smooth the trace at time zero.
The cutoff is purely spatial, and the only spatial derivatives of the
density needed in the test class have order at most two. -/
theorem density_probe (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) (bt : b ≤ T) (k n : ℕ) :
    Probe (basisAt (n := n)) T (densityTest f k s b) (densityTime f a k s b) ∧
    Second (basisAt (n := n)) T (densityTest f k s b) := by
  have d := (h.reference mom).toRegular
  have y := test_smooth d hs sb k n
  refine ⟨⟨time_ac d hs sb bt k,?_,time_derivative d sb k,
    fun t => (y t).of_le (by decide),?_,⟨_,global_bound h hs sb k⟩,
    PhysicalProbe.test_lp h mom hs sb T k n,PhysicalProbe.time_lp h mom hs sb T k n,
    fun i => first_lp d hs sb T k (basisAt i)⟩,
    y,fun i j => second_lp d hs sb T k (basisAt j) (basisAt i)⟩
  · intro x
    simp [densityTest,ramp_zero sb hs.le]
  intro t
  exact HasCompactSupport.intro (cutoff_compact k)
    (fun x hx => image_eq_zero_of_notMem_tsupport (f := fun y => densityTest f k s b (t,y))
      (mt (@test_support n f k s b t x) hx))

end KacLandau.Hierarchy.Exchange
end

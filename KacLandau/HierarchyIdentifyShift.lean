import KacLandau.HierarchyIdentifyCharge
import KacLandau.HierarchyIdentifyExchange
import KacLandau.HierarchyIdentifyIterate

/-! # Evaluation of each exchanged row by the weak charge -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem shift_integral (h : ∀ y, 0 < P y) (s : Spatial γ P.val)
    (r : Good γ M L P b)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (i : Fin (n+1)) (me : Measurable u) (j : MemLp u 2 (law (n+1) P.prob))
    (a : Integrable (fun z => leftVal u z * kernel γ P g i z) (measure P n)) :
    (∫ z, leftVal u z * kernel γ P g i z ∂measure P n) =
      samePair P.prob (directedRatio γ P) u (quotient P g ∘ place i) -
      bilinear γ P u (quotient P g ∘ place i) := by
  have R := regular s h m k i
  obtain ⟨l,y⟩ := same_flat r.two j R.1 R.2.1
  obtain ⟨c,d⟩ := charge_flat r.density R me j
  rw [y,d,(left_iter a).2,(left_iter l).2,← integral_sub (left_iter l).1 c]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [leftVal,rightVal,integral_const_mul,exchange h s m k,split,mul_sub]

end KacLandau.Hierarchy.Exchange.Identify
end

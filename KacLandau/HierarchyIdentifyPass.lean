import KacLandau.HierarchyIdentifyTruncate
import KacLandau.HierarchyIdentifyCharge

/-! # Passage from bounded symmetric slices to weighted L² arguments -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

namespace Approx
variable {U : ℕ → Config (n+1) → ℝ} {D : ℕ → Config (n+1+2) → ℝ}
    {V : Velocity × Velocity → ℝ}

theorem same (z : Approx (law (n+1) P.prob) u U)
    (c : MemLp V 2 (P.prob.prod P.prob)) (j : Measurable w) (b : ∃ B, ∀ x, |w x| ≤ B) :
    Tendsto (fun k => samePair P.prob V (U k) w) atTop (𝓝 (samePair P.prob V u w)) := by
  obtain ⟨i,e⟩ := same_flat c z.lp j b
  simp only [e,(same_flat c (z.mem _) j b).2]
  have y : Approx (measure P n) (leftVal u) (fun k => leftVal (U k)) :=
    z.comp ((mp_insert P.prob n).comp (measurePreserving_fst.prod (MeasurePreserving.id _)))
  exact y.pair i

theorem higher (z : Approx (law (n+1+2) P.prob) d D)
    (c : MemLp V 2 (P.prob.prod P.prob)) (j : Measurable w) (b : ∃ B, ∀ x, |w x| ≤ B) :
    Tendsto (fun k => higherLevel P.prob V w (D k)) atTop (𝓝 (higherLevel P.prob V w d)) := by
  obtain ⟨i,e⟩ := higher_flat c z.lp j b
  simp only [e,(higher_flat c (z.mem _) j b).2]
  have y : Approx (measure P (n+1)) (upperVal d) (fun k => upperVal (D k)) :=
    z.comp (mp_insert_two P.prob (n+1))
  exact y.pair i

theorem charge (z : Approx (law (n+1) P.prob) u U)
    (c : Slice γ M L P) (j : RegularTest γ P w) :
    Tendsto (fun k => bilinear γ P (U k) w) atTop (𝓝 (bilinear γ P u w)) := by
  obtain ⟨i,e⟩ := charge_flat c j z.meas z.lp
  simp only [e,(charge_flat c j (z.measurable _) (z.mem _)).2]
  have y : Approx ((law n P.prob).prod P.prob) (split u) (fun k => split (U k)) :=
    z.comp (split_mp P n)
  exact y.pair i

theorem entry (z : Approx (law (n+1) P.prob) u U)
    (c : Good γ M L P b) (j : RegularTest γ P w) :
    Tendsto (fun k => single γ P b (U k) w) atTop (𝓝 (single γ P b u w)) :=
  ((z.charge c.density j).add (z.same c.one j.1 j.2.1)).sub (z.same c.two j.1 j.2.1)

theorem ordered (z : Approx (law (n+1) P.prob) u U)
    (y : Approx (law (n+1+2) P.prob) d D) (c : Good γ M L P b)
    (s : Spatial γ P.val) (h : ∀ v, 0 < P v)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val) :
    Tendsto (fun k => Exchange.source γ P b (U k) (quotient P g) (D k))
      atTop (𝓝 (Exchange.source γ P b u (quotient P g) d)) := by
  obtain ⟨j,r⟩ := quotient_bound s.toProfile h m k
  exact (tendsto_finsetSum Finset.univ (fun l _ =>
    (z.comp (place_mp P (Fin.last n))).entry c (regular s h m k l))).add
      (((y.comp (lastTwo_mp P (n+1))).higher c.interaction j r).const_mul _)

end Approx

end KacLandau.Hierarchy.Exchange.Identify
end

import KacLandau.HierarchyChargeRows
import KacLandau.HierarchyMollPatch

/-! # Identification on the support of a moving tensor test -/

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

namespace Cylinder
variable (p : Cylinder γ T f a v n k s b)

include p

theorem weighted_source (sb : s < b) :
    ∀ᵐ t ∂times T, ∀ ψ : Config (n+1) → ℝ, Measurable ψ →
      (∃ D, ∀ x, ‖ψ x‖ ≤ D) →
      (∫ x, densityTest f k s b (t,x) * ψ x * p.g t x) =
        ramp s b t * source γ (f t) (a t) (v (n+1) t)
          (fun x => cutoff k x * ψ x) (v (n+1+2) t) := by
  filter_upwards [p.forcing] with t ht ψ m bd
  by_cases l : s < t
  · rw [← ht l ψ m bd,← PDF.prob_tensor,PDF.expect,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [densityTest]; ring)
  have r : ramp s b t = 0 := by
    rw [ramp,max_eq_left (sub_nonpos.mpr (le_of_not_gt l)),min_eq_right (sub_nonneg.mpr sb.le)]
  simp [densityTest,r]

theorem support_match (sb : s < b) :
    ∀ᵐ t ∂times T, ∀ᵐ x : Config (n+1),
      p.U t x = v (n+1) t x ∨ densityTest f k s b (t,x) = 0 ∧
        testDiv basisAt p.H p.B (densityTest f k s b) (t,x) = densityTime f a k s b (t,x) := by
  filter_upwards [p.agree] with t ht
  rcases lt_or_ge s t with l|l
  · exact (ht l).mono fun _ x => Or.inl x
  · exact ae_of_all _ fun x => Or.inr (off_time f a k l sb p.H p.B x)

theorem probe_drift (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) :
    ∀ᵐ z ∂space (n+1) T, active (densityTest f k s b) (densityTime f a k s b) z →
    ∀ i, (∑ j, partialAt (basisAt j) (p.A i j) z) = p.B i z.1 z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T)))] with z hz e
  obtain ⟨l,y⟩ := active_support f a sb e
  exact p.row ((h.reference mom).spatial (hs.trans l)) ⟨l,hz.2⟩ y

theorem probe_scalar (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) :
    ∀ᵐ z ∂space (n+1) T, densityTest f k s b z ≠ 0 →
      p.G z.1 z.2 = p.g z.1 z.2 + divB basisAt p.B z * p.U z.1 z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T)))] with z hz e
  obtain ⟨l,y⟩ := active_support f a (z := z) (k := k) sb (.inl (subset_tsupport _ e))
  exact (p.scalar _ ⟨l,hz.2⟩ _ y).trans (by
    rw [show divB basisAt p.B z = _ from
      p.div_ext ((h.reference mom).spatial (hs.trans l)) ⟨l,hz.2⟩ y])

end Cylinder

end KacLandau.Hierarchy.Exchange
end

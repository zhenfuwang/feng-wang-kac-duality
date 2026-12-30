import KacLandau.HierarchyPhysicalSystem
import KacLandau.HierarchyPhysicalView

/-! # Testing the physical source on compactly supported functions -/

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

namespace Physical


theorem compact_mul {g ψ : Config n → ℝ} (p : Positive f a) (ht : 0 < t)
    (i : MemLp (fun x => √((f t).tensor n x) * g x) 2 volume)
    (m : Continuous ψ) (k : HasCompactSupport ψ) :
    Integrable (fun x => g x * ψ x) := by
  have c : Continuous ((f t).tensor n).val := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (Trace.tensor_joint p.toRegular ht x).comp
        (show ContinuousAt (fun y => (t,y)) x by fun_prop)
  have y := m.mul (c.sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (p.tensor ht x)).ne')
  refine (i.integrable_mul (y.memLp_of_hasCompactSupport (p := 2) k.mul_right)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply,Pi.inv_apply]
  have d := (Real.sqrt_pos.mpr (p.tensor ht x)).ne'
  field_simp

theorem raw_source {g : ℝ → Config (n+1) → ℝ} (p : Positive f a)
    (r : Represents γ T f a v g) {ψ : Config (n+1) → ℝ}
    (m : Continuous ψ) (k : HasCompactSupport ψ) :
    ∀ᵐ t ∂times T, functional γ f a v n t (fun x => ψ x / (f t).tensor (n+1) x) =
      ∫ x, g t x * ψ x := by
  have e := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at e
  filter_upwards [r,e] with t a ht
  have c : Continuous ((f t).tensor (n+1)).val := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (Trace.tensor_joint p.toRegular ht.1 x).comp
        (show ContinuousAt (fun y => (t,y)) x by fun_prop)
  let w (x) := ψ x / (f t).tensor (n+1) x
  have b : Continuous w := m.div c fun x => (p.tensor ht.1 x).ne'
  have d : HasCompactSupport w := by
    simp only [w,div_eq_mul_inv]
    exact k.mul_right
  rw [functional,← a w b.measurable d (d.exists_bound_of_continuous b),
    ← PDF.prob_tensor,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have pos := p.tensor ht.1 x
  unfold w
  field_simp

end Physical

end KacLandau.Hierarchy.Exchange
end

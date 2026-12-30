import KacLandau.HierarchyPhysicalSpace
import KacLandau.HierarchyPhysicalLinear

/-! # Realization on the fixed Lebesgue Hilbert space -/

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


open scoped RealInnerProductSpace
def functional (γ : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (n : ℕ) (t : ℝ) (w : Config (n+1) → ℝ) :=
  source γ (f t) (a t) (v (n+1) t) w (v (n+1+2) t)

def Realizes (γ : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (t : ℝ) (R : Bridge.Space (n+1)) :=
  ∀ w : Config (n+1) → ℝ, Measurable w → MemLp w 2 (law (n+1) (f t).prob) →
    functional γ f a v n t w = ∫ x, R x * (√((f t).tensor (n+1) x) * w x)

def pull (f : Curve) (g : Bridge.Space n) := unlift f (fun z => g z.2)

theorem pull_lp (f : Curve) (g : Bridge.Space n) (t : ℝ) :
    MemLp (pull f g t) 2 (law n (f t).prob) := by
  have m : Measurable (fun z : ℝ × Config n => g z.2) := ((Lp.stronglyMeasurable g).measurable.comp (measurable_snd (α := ℝ)))
  exact (unlift_slice f m t (Lp.memLp g) (B := √(∫ x, g x ^ 2))
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm.le).1

theorem Realizes.test {R : Bridge.Space (n+1)} (e : Realizes γ f a v t R)
    (p : Positive f a) (ht : 0 < t) (g : Bridge.Space (n+1)) :
    functional γ f a v n t (pull f g t) = ⟪R,g⟫ := by
  have m := unlift_joint p.toRegular ((Lp.stronglyMeasurable g).measurable.comp
    (measurable_snd (α := ℝ)))
  rw [e (pull f g t) (m.at_time ht) (pull_lp _ _ _),L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [pull,unlift,Real.inner_apply]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (p.tensor ht x)).ne'])

theorem slices
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (n : ℕ) :
    ∃ (R : ℝ → Bridge.Space (n+1)) (Y : ℝ → ℝ), MemLp Y 2 (times T) ∧
      ∀ᵐ t ∂times T, ‖R t‖^2 ≤ Y t^2 ∧ Realizes γ f a v t (R t) := by
  obtain ⟨U,W,l,e⟩ := rates_two h info mom tp
  let Y := fun t => control γ U W (f t) (a t) * ((2*(((n+1:ℕ):ℝ))+2)*|A|)
  have i : MemLp Y 2 (volume.restrict (Ioc 0 T)) := l.mul_const _
  have x := cap_bound cap (n+1)
  have y := cap_bound cap (n+1+2)
  have r := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at x y r e i
  let S (t : ℝ) (u : Bridge.Space (n+1)) := ‖u‖^2 ≤ Y t^2 ∧ Realizes γ f a v t u
  have z : ∀ᵐ t ∂times T, ∃ u, S t u := by
    filter_upwards [r,x,y,e,sp (n+1),sp (n+1+2)] with t ht b c d j k
    exact spatial_riesz (A := Y t) (f t) (functional γ f a v n t)
      (fun l p r e => source_linear d ((m _).at_time ht.1) j k l p r e)
      (fun _ l => source_norm d ((m _).at_time ht.1) j l k b.2 c.2)
  classical
  let R := fun t => if h : ∃ u, S t u then h.choose else 0
  refine ⟨R,Y,i,?_⟩
  filter_upwards [z] with t ht
  change S t (R t)
  rw [show R t = ht.choose from dite_eq_left ht]
  exact ht.choose_spec

end Physical

end KacLandau.Hierarchy.Exchange
end

import KacLandau.HierarchyPhysicalTime
import KacLandau.HierarchyPhysicalRiesz
import KacLandau.HierarchyPhysicalDenseSpatial

/-! # A jointly measurable realization of the exchange and higher-level terms -/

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
theorem charge_measurable (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (T : ℝ) (n : ℕ) : ChargeMeas γ T f n := by
  intro u w m j i k
  obtain ⟨U,W,r⟩ := (h.reference mom).horizon mom T
  have p := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at p
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun l : ℕ =>
    (approx_joint (h.reference mom).toRegular m j γ (shrink l)).aestronglyMeasurable) ?_
  filter_upwards [p,i,k] with t ht a b
  simp only [posTime_eq ht.1]
  exact charge_tendsto_spatial (h.spatial ht.1) (r.slice (Ioc_subset_Icc_self ht))
    (m.at_time ht.1) a b

theorem represent
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (n : ℕ) : ∃ g : ℝ → Config (n+1) → ℝ, Rows.Joint g ∧ Represents γ T f a v g := by
  obtain ⟨R,Y,_,e⟩ := slices h info mom tp sp m cap n
  have p := positive_reference h mom
  have x := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at x
  have meas (g : Bridge.Space (n+1)) :
      AEStronglyMeasurable (fun t => ⟪R t,g⟫) (times T) := by
    refine (source_time h mom sp m (charge_measurable h mom T n) g).congr ?_
    filter_upwards [x,e] with t ht d
    exact d.2.test p ht.1 g
  obtain ⟨G,j,q⟩ := realize R meas
  refine ⟨unlift f G,unlift_joint p.toRegular j,?_⟩
  filter_upwards [x,e,q] with t ht r eq ψ mψ _ b
  obtain ⟨B,b⟩ := b
  have i : MemLp ψ 2 (law (n+1) (f t).prob) :=
    MemLp.of_bound mψ.aestronglyMeasurable B (ae_of_all _ b)
  refine Eq.trans ?_ (r.2 ψ mψ i).symm
  rw [← PDF.prob_tensor,PDF.expect]
  refine integral_congr_ae (eq.mono fun x hx => ?_)
  change G (t,x) = R t x at hx
  simp only [unlift,hx]
  have z := p.tensor ht.1 x
  have nz := (Real.sqrt_pos.mpr z).ne'
  field_simp
  nlinarith only [congrArg (fun a => a * ψ x * R t x) (Real.sq_sqrt z.le)]

end Physical

end KacLandau.Hierarchy.Exchange
end

import KacLandau.HierarchyDirectWeakSign

/-! # An exact balance retaining the weak gradient term -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

def heatSlice (p : Patch γ T f a v n k s B) (E : Index (n+1) → ℝ × Config (n+1) → ℝ)
    (t : ℝ) := ∫ x, heat (truncation k) p.A p.W p.U E (t,x)

theorem balance (p : Patch γ T f a v n k s B)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r)) (w : Derivatives basisAt T p.U E) :
    let H := fun t => ramp s B t * remainder γ k n f a v t -
      window s B t * mass k (f t) (v (n+1) t)
    let Y := fun t => H t - heatSlice p E t
    IntegrableOn Y (Ioc 0 T) ∧ (∫ t in Ioc (0:ℝ) T, Y t) = 0 := by
  let β := truncation k
  let X := fun z => (testDiv basisAt p.A p.B p.W z - p.Q z) * β.val (p.U z.1 z.2)
  let Y := fun z => p.W z * β.first (p.U z.1 z.2) * p.g z
  have d : Integrable X (space (n+1) T) :=
    ((testDiv_lp p.flux).sub p.probe.time_lp).integrable_mul (β.lp p.eqn.field.lp)
  have j : Integrable Y (space (n+1) T) := by
    refine ((p.probe.factor_lp β p.eqn.field.lp).integrable_mul p.scalar).congr ?_
    exact ae_of_all _ fun z => by simp only [Y,Pi.mul_apply,Moll.factor,Function.uncurry,mul_comm (p.W z)]
  obtain ⟨i,u⟩ := p.eqn.identity p.matrix w p.probe p.drift p.flux p.scalar p.localize β
  have h : (∫ z, X z - Y z ∂space (n+1) T) = ∫ z, heat β p.A p.W p.U E z ∂space (n+1) T := by
    rw [integral_sub d j,sub_eq_iff_eq_add',← show
      (∫ z, factor β p.W (Function.uncurry p.U) z * p.g z ∂space (n+1) T) =
        ∫ z, Y z ∂space (n+1) T from integral_congr_ae (ae_of_all _ fun z => by
          simp only [Y,Moll.factor,Function.uncurry,mul_comm (p.W z)])]
    exact u.symm
  let H := fun t => ramp s B t * remainder γ k n f a v t -
    window s B t * mass k (f t) (v (n+1) t)
  have eq : (fun t => ∫ x, X (t,x) - Y (t,x)) =ᵐ[volume.restrict (Ioc 0 T)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1)),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self p.transport,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self p.forcing,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self p.agree,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self d.prod_right_ae,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self j.prod_right_ae]
      with t ht ut c q l dx dy
    have mt := (m (n+1)).at_time ht.1
    have x : (∫ x, X (t,x)) = ramp s B t * boundary γ k (f t) (v (n+1) t) -
        window s B t * mass k (f t) (v (n+1) t) := by
      refine Eq.trans (integral_congr_ae ?_) (c _ (β.continuous.measurable.comp mt) (β.lp ut))
      filter_upwards [l] with z hz
      rcases hz with a|a
      · simp only [X,a]; rfl
      · simp only [X,a.2,sub_self,zero_mul]
    have y : (∫ x, Y (t,x)) =
        ramp s B t * source γ (f t) (a t) (v (n+1) t) (test k (v (n+1) t)) (v (n+1+2) t) := by
      refine Eq.trans (integral_congr_ae ?_) (q _ (β.first_cont.measurable.comp mt)
        ⟨_,fun x => β.bound.choose_spec (v (n+1) t x)⟩)
      filter_upwards [l] with z hz
      rcases hz with a|a
      · simp only [Y,a]; rfl
      · simp only [Y,a.1,zero_mul]
    rw [integral_sub dx dy,x,y]
    unfold H remainder
    ring

  rw [integral_prod (fun z => X z - Y z) (d.sub j),integral_prod _ i,times,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,integral_congr_ae eq] at h
  have g := (d.sub j).integral_prod_left
  have l := i.integral_prod_left
  rw [times,← Measure.restrict_congr_set Ioc_ae_eq_Icc] at g l
  exact ⟨(g.congr eq).sub l,(integral_sub (g.congr eq) l).trans (sub_eq_zero.mpr h)⟩

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

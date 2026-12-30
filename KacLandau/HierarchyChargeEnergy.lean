import KacLandau.HierarchyChargePatch

/-! # From the linear local formulation to truncated energy inequalities -/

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

def remainder (γ : ℝ) (k : ℕ) (n : ℕ) (f : Curve) (a : ScalarField)
    (v : Levels) (t : ℝ) :=
  boundary γ k (f t) (v (n+1) t) -
    source γ (f t) (a t) (v (n+1) t) (test k (v (n+1) t)) (v (n+1+2) t)

theorem Patch.truncated (p : Patch γ T f a v n k s b)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r)) (sb : s < b) :
    let H := fun t => ramp s b t * remainder γ k n f a v t -
      window s b t * mass k (f t) (v (n+1) t)
    IntegrableOn H (Ioc 0 T) ∧ 0 ≤ ∫ t in Ioc (0:ℝ) T, H t := by
  let β := truncation k
  let X := fun z => (testDiv basisAt p.A p.B p.W z - p.Q z) * β.val (p.U z.1 z.2)
  let Y := fun z => p.W z * β.first (p.U z.1 z.2) * p.g z
  have d : Integrable X (space (n+1) T) :=
    ((testDiv_lp p.flux).sub p.probe.time_lp).integrable_mul (β.lp p.eqn.field.lp)
  have j : Integrable Y (space (n+1) T) := by
    refine ((p.probe.factor_lp β p.eqn.field.lp).integrable_mul p.scalar).congr ?_
    exact ae_of_all _ fun z => by simp only [Y,Pi.mul_apply,Moll.factor,Function.uncurry,mul_comm (p.W z)]
  have h : 0 ≤ ∫ z, X z - Y z ∂space (n+1) T := by
    rw [integral_sub d j]
    refine sub_nonneg.mpr (p.eqn.renormalized_inequality p.matrix p.probe p.drift p.flux
      p.scalar p.localize β (fun x => ?_) ?_)
    · change 0 ≤ curve k x
      unfold curve den
      positivity
    filter_upwards [p.weight] with z hz
    rw [hz]
    exact mul_nonneg (mul_nonneg (le_min (sub_nonneg.mpr sb.le) (le_max_left _ _))
      (shellCut_nn _ _)) (PDF.nonneg _ _)
  let H := fun t => ramp s b t * remainder γ k n f a v t -
    window s b t * mass k (f t) (v (n+1) t)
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
    have x : (∫ x, X (t,x)) = ramp s b t * boundary γ k (f t) (v (n+1) t) -
        window s b t * mass k (f t) (v (n+1) t) := by
      refine Eq.trans (integral_congr_ae ?_) (c _ (β.continuous.measurable.comp mt) (β.lp ut))
      filter_upwards [l] with z hz
      rcases hz with a|a
      · simp only [X,a]; rfl
      · simp only [X,a.2,sub_self,zero_mul]
    have y : (∫ x, Y (t,x)) =
        ramp s b t * source γ (f t) (a t) (v (n+1) t) (test k (v (n+1) t)) (v (n+1+2) t) := by
      refine Eq.trans (integral_congr_ae ?_) (q _ (β.first_cont.measurable.comp mt)
        ⟨_,fun x => β.bound.choose_spec (v (n+1) t x)⟩)
      filter_upwards [l] with z hz
      rcases hz with a|a
      · simp only [Y,a]; rfl
      · simp only [Y,a.1,zero_mul]
    rw [integral_sub dx dy,x,y]
    unfold H remainder
    ring
  rw [integral_prod (fun z => X z - Y z) (d.sub j),times,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    integral_congr_ae eq] at h
  have g := (d.sub j).integral_prod_left
  rw [times,← Measure.restrict_congr_set Ioc_ae_eq_Icc] at g
  exact ⟨g.congr eq,h⟩

end KacLandau.Hierarchy.Exchange
end

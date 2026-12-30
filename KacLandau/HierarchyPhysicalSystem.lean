import KacLandau.HierarchyPhysicalAction
import KacLandau.HierarchyPhysicalExt
import KacLandau.HierarchyPhysicalProbe
import KacLandau.HierarchyPhysicalLift
import KacLandau.HierarchyPhysicalMultiplier

/-! # Constructing every local linear equation from physical distributional tests -/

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


theorem Represents.on_shell {g G : ℝ → Config (n+1) → ℝ} (r : Represents γ T f a v g)
    (p : ∀ᵐ t ∂times T, ∀ x, G t x = rise s t * g t x) (hs : 0 < s) (k : ℕ) :
    ∀ᵐ t ∂times T, s < t → ∀ ψ : Config (n+1) → ℝ, Measurable ψ →
      (∃ D, ∀ x, ‖ψ x‖ ≤ D) →
      (∫ x, cutoff k x * ψ x * G t x ∂law (n+1) (f t).prob) =
        source γ (f t) (a t) (v (n+1) t) (fun x => cutoff k x * ψ x) (v (n+1+2) t) := by
  filter_upwards [r,p] with t rt e ht ψ m b
  simp only [e,(rise_on hs ht).1,one_mul]
  refine rt _ ((cutoff_smooth _).continuous.measurable.mul m) (cutoff_compact _).mul_right ?_
  obtain ⟨D,h⟩ := b
  refine ⟨D,fun x => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PhysicalProbe.cutoff_norm _ _)).trans (h x)

set_option maxHeartbeats 800000 in
theorem Weak.localize (q : Weak γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) : LinearSystem γ T f a v := by
  intro n k s b hs sb bt
  obtain ⟨g,mg,r,y⟩ := q n
  have d := half_pos hs
  have l := half_lt_self hs
  have z := l.trans (sb.trans_le bt)
  have p := positive_reference h mom
  have me : Measurable (rise s) := (PhysicalProbe.ramp_lip _ _).continuous.measurable.div_const _
  have j : Measurable (speed s) :=
    (measurable_const.indicator measurableSet_Ioc).div_const _
  have i := forcing_lp r mg h info mom tp sp m cap
  obtain ⟨U,u,u',_⟩ := localize_weight p d (m _) (cap (n+1)).l2 me
    (rise_bound hs) (fun t ht => (rise_off hs t ht).1)
  obtain ⟨G,g₁,g',_⟩ := localize_weight p d mg i me
    (rise_bound hs) (fun t ht => (rise_off hs t ht).1)
  obtain ⟨W,w,w',w₀⟩ := localize_weight p d (m _) (cap (n+1)).l2 j
    (speed_bound hs) (fun t ht => (rise_off hs t ht).2)
  have a' := y _ _ (rise_ac s T) (rise_derivative hs T)
    ⟨_,d,rise_off hs⟩ ⟨_,speed_bound hs⟩
  obtain ⟨κ,C,H,B,kp,ex,lip,ell,coeff,drift,bd⟩ := physical_extension h mom d z (n+1) k
  have probe := density_probe h mom hs sb bt k (n+1)
  refine ⟨⟨κ,C,U,(fun i j t => block γ f i j (max (s/2) (min t T))),H,B,
    localRhs γ s T f U G W,G,kp,u,matrix_local h mom d z u,
    loc_sum (loc_sum g₁ (scalar_local h mom d z u)) w,g₁,?_,?_,?_,ex,lip,ell,
    coeff,drift,?_,?_,r.on_shell g' hs k,probe.1,probe.2⟩⟩
  · intro ψ sm c
    refine ramps_congr (a' ψ sm c) ?_ (local_action γ f hs u' g' w' ψ)
    filter_upwards [u'] with t ht
    simp only [ht]
  · filter_upwards [u'] with t ht st
    exact ae_of_all _ fun x => by simp only [ht,(rise_on hs st).1,one_mul]
  · intro t ht i j
    rw [min_eq_left ht.2,max_eq_right (l.trans ht.1).le]
  · exact fun t ht => bd t ⟨l.trans ht.1,ht.2⟩
  · intro t ht x _
    rw [localRhs,w₀ t (rise_on hs ht.1).2 x,add_zero,min_eq_left ht.2,max_eq_right (l.trans ht.1).le]

end Physical

end KacLandau.Hierarchy.Exchange
end

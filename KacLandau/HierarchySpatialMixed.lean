import KacLandau.HierarchySpatialSlots

/-! # The internal and mixed collision sums after testing -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem reverse (i j : Fin N) (s : Labels N) :
    L γ H P W s j i = L γ H P W s i j := by
  have k (v : Velocity) : kick j i v = -kick i j v := by
    funext r
    rw [kick_apply,Pi.neg_apply,kick_apply,neg_sub]
  unfold L pair
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [edgeAction]
  rw [← neg_sub (x i)]
  simp only [pairOp,contract,dot,diffusion_neg,drift_neg,relGrad,relHess,k,
    map_neg,_root_.neg_apply,neg_neg,neg_mul_neg]

namespace Placement

variable (r : Placement γ t f a p q S G H W e)
include r
local notation "E" => entries (weightAt γ (f t) (a t) G p q) (f t) W e
local notation "A" => L γ H (f t) W
local notation "D₀" => D H (f t) (a t) W

theorem internal : Match e S (innerBlock A) (Rows.inner E) := by
  intro u hu
  rw [innerBlock,blockSum,Rows.inner,sum_image r.inj.injOn]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_image r.inj.injOn]
  exact sum_congr rfl fun j hj => edge_draw r.inj hi hj (fun _ l => r.agree _ (hu l))
    r.smooth (r.mixed_smooth _) r.lo r.up

theorem mixed_entry (hu : u ⊆ S) (hi : i ∈ u) {k : Fin N} (hk : k ∈ (u.image e)ᶜ) :
    A (u.image e) (e i) k = E (.edge i p) (insert p u) := by
  obtain ⟨b,hb,bp,y⟩ := place_one r.inj (mt (@hu p) r.left) hk
  have z (v : Fin R) (hv : v ∈ insert p u) (ne : v ∉ u) : G v = f t := by
    rw [(mem_insert.mp hv).resolve_right ne]
    exact r.rest _ r.left
  obtain ⟨a₁,a₂⟩ := relabel hb y (subset_insert p u) (fun _ l => r.agree _ (hu l)) z
  have m := edge_draw (W := W) hb (mem_insert_of_mem hi) (mem_insert_self p u)
    a₂ r.smooth (a₁.symm ▸ r.mixed_smooth (u.image e)) r.lo r.up
  rw [L,a₁,bp,y _ hi,view_change hb r.inj r.sym] at m
  exact m

theorem mixed : Match e S (mixedBlock A) (Rows.outer p E) := by
  intro u hu
  let s := u.image e
  have y : blockSum (A s) s sᶜ = (sᶜ.card : ℝ) * Rows.outer p E u := by
    unfold blockSum
    rw [show s = u.image e from rfl,sum_image r.inj.injOn,Rows.outer,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_congr rfl (fun j hj => r.mixed_entry hu hi hj),sum_const,nsmul_eq_mul]
  have z : blockSum (A s) sᶜ s = blockSum (A s) s sᶜ := by
    unfold blockSum
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => reverse _ _ _
  have b : 0 < (sᶜ.card : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (r.hidden hu)
  change mixedBlock A s = _
  rw [mixedBlock,z,y]
  field_simp
  ring

end Placement

end KacLandau.Hierarchy.SpatialRows
end

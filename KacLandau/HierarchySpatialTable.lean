import KacLandau.HierarchySpatialSigned

/-! # Identification with the fourteen spatial tests

Even the empty cumulant causes no additive error under the affine
normalization of the observable. Each spatial weight integrates to zero.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

open Compactness Duality Scaling

theorem shift_zero {D : Kind R → Config R → ℝ}
    (h : ∀ w : Test (Config N), Rows.Centered p q (entries D P w e)) :
    ∀ l, (∫ x, D l x) = 0 := by
  let w : Test (Config N) := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have m (x : Config R) : view P w e ∅ x = 1 := by simp [view,marginal,w]
  intro l
  have c : entries D P w e l ∅ = 0 := by
    cases l with
    | edge i j => exact (h w).edge i j _ (notMem_empty _) (notMem_empty _)
    | kernel => exact (h w).first _ (notMem_empty _)
    | score => exact (h w).score _ (notMem_empty _)
  simpa only [entries,pair,m,mul_one] using c

theorem weighted (h : Reference γ f a) (ht : 0 < t) {U : ℝ → Config R → ℝ}
    (d : ContDiff ℝ 2 (U t)) (test : ∀ x, U t x * (f t).tensor R x = product G x)
    (p q : Fin R) (l : Kind R) :
    ∀ᵐ x, weightAt γ (f t) (a t) G p q l x =
      (f t).tensor R x * Rows.adjoint γ f a p q U l t x := by
  cases l with
  | edge i j =>
    have z := adjoint_edge h ht p q d i j
    rw [show (fun x => U t x * (f t).tensor R x) = (product G).val from funext test] at z
    exact z
  | kernel | score =>
    refine ae_of_all _ fun x => ?_
    simp only [weightAt,Rows.adjoint,← test]
    ring

namespace Placement

variable (r : Placement γ t f a p q S G H W e)
include r
local notation "E" => entries (weightAt γ (f t) (a t) G p q) (f t) W e
local notation "A" => L γ H (f t) W
local notation "D₀" => D H (f t) (a t) W

theorem centered (w : Test (Config N)) :
    Rows.Centered p q (entries (weightAt γ (f t) (a t) G p q) (f t) w e) :=
  cancellation r.ref r.pos r.lo r.up (r.rest _ r.left) (r.rest _ r.right) r.distinct r.smooth r.inj

theorem table_eq (h : R ≤ N) {U : ℝ → Config R → ℝ}
    (d : ContDiff ℝ 2 (U t)) (test : ∀ x, U t x * (f t).tensor R x = product G x)
    (k : ℕ) (B : ℝ) :
    onSlice f (Rows.adjoint γ f a p q U)
      (fun n _ => projected (f t).prob (signed k B W) n) t =
        fun l u => (2 * B^k) * Rows.diff E l u := by
  funext l u
  let D := weightAt γ (f t) (a t) G p q
  have i := weight_int r.ref r.pos r.lo r.up (r.rest _ r.left)
    (r.rest _ r.right) r.distinct r.smooth
  refine Eq.trans ?_ (signed_table D i (shift_zero r.centered) r.inj h r.sym (f t) B k l u)
  rw [onSlice,← PDF.prob_tensor,PDF.expect]
  apply integral_congr_ae
  filter_upwards [weighted r.ref r.pos d test p q l] with x hx
  dsimp only [D]
  rw [hx]
  ring

theorem split (h : R ≤ N) {U : ℝ → Config R → ℝ}
    (d : ContDiff ℝ 2 (U t)) (test : ∀ x, U t x * (f t).tensor R x = product G x)
    (k : ℕ) {B : ℝ} (bp : 0 < B) :
    Split (contrast (innerBlock A)) (contrast (mixedBlock A)) (contrast (externalBlock A D₀))
      (contrast (timeBlock D₀)) (S.image e)
      (fun l => (2 * B^k)⁻¹ * contractions f (Rows.adjoint γ f a p q U) p q S
        (fun n _ => projected (f t).prob (signed k B W) n) t l) := by
  simp only [contractions,r.table_eq h d test,terms_smul,
    inv_mul_cancel_left₀ (show 2 * B^k ≠ 0 by positivity)]
  exact transfer r.inj r.internal r.mixed r.external r.time_block
    (Rows.split (r.centered W) r.left r.right r.distinct)

end Placement

end KacLandau.Hierarchy.SpatialRows
end

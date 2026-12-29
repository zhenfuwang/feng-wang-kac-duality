import KacLandau.HierarchySpatialHidden

/-! # The ordered hidden pair in the weak hierarchy -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

namespace Placement

variable (r : Placement γ t f a p q S G H W e)
include r
local notation "E" => entries (weightAt γ (f t) (a t) G p q) (f t) W e
local notation "A" => L γ H (f t) W
local notation "D₀" => D H (f t) (a t) W

theorem kernel_entry (hu : u ⊆ S) {k l : Fin N} (hk : k ∈ (u.image e)ᶜ)
    (hl : l ∈ (u.image e)ᶜ) (d : k ≠ l) :
    (∫ x, directedKernel γ (f t) (a t) (x k,x l) * W x ∂(product (mix H (u.image e) (f t))).prob) =
      E .kernel (insert p (insert q u)) := by
  obtain ⟨b,hb,bp,bq,y⟩ := place_two r.inj (mt (@hu p) r.left)
    (mt (@hu q) r.right) r.distinct hk hl d
  have z (v : Fin R) (hv : v ∈ insert p (insert q u)) (ne : v ∉ u) : G v = f t := by
    simp only [mem_insert,ne,or_false] at hv
    rcases hv with rfl|rfl
    · exact r.rest _ r.left
    exact r.rest _ r.right
  have j : u ⊆ insert p (insert q u) := (subset_insert q u).trans (subset_insert _ _)
  have k₀ : mix H (u.image e) (f t) k = f t := ite_eq_right (mem_compl.mp hk)
  have l₀ : mix H (u.image e) (f t) l = f t := ite_eq_right (mem_compl.mp hl)
  refine transport_mul r.inj hb y j (fun _ v => r.agree _ (hu v)) z r.sym
    (fun x => directedKernel γ (f t) (a t) (x k,x l))
    (fun x => directedKernel γ (f t) (a t) (x p,x q))
    (double_int r.ref r.pos r.lo r.up k₀ l₀ d) ?_
  intro x w
  rw [← bp,← bq,drawn hb (mem_insert_self _ _),drawn hb (mem_insert_of_mem (mem_insert_self _ _))]

theorem external : Match e S (externalBlock A D₀) (Rows.two p q E) := by
  intro u hu
  let s := u.image e
  let F := product (mix H s (f t))
  let Z := Rows.two p q E u
  let Y (k l : Fin N) (x : Config N) :=
    (if k = l then 0 else directedKernel γ (f t) (a t) (x k,x l)) * W x
  have v (k) (hk : k ∈ sᶜ) : mix H s (f t) k = f t := ite_eq_right (mem_compl.mp hk)
  have j (k) (hk : k ∈ sᶜ) (l) (hl : l ∈ sᶜ) : Integrable (Y k l) F.prob := by
    by_cases d : k = l
    · simp [Y,d]
    simp only [Y,d,↓reduceIte]
    exact W.mul (double_int r.ref r.pos r.lo r.up (v k hk) (v l hl) d)
  have c (k) (hk : k ∈ sᶜ) :
      (∑ l ∈ sᶜ, ∫ x, Y k l x ∂F.prob) = (sᶜ.card - 1 : ℝ) * Z := by
    rw [← add_sum_erase _ _ hk,show (∫ x, Y k k x ∂F.prob) = 0 by simp [Y],zero_add]
    have b (l) (hl : l ∈ sᶜ.erase k) : (∫ x, Y k l x ∂F.prob) = Z := by
      obtain ⟨d,hl⟩ := mem_erase.mp hl
      simp only [Y,d.symm,↓reduceIte]
      exact r.kernel_entry hu hk hl d.symm
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul,card_erase_of_mem hk,
      Nat.cast_sub (card_pos.mpr ⟨k,hk⟩),Nat.cast_one]
  have n : (2 : ℝ) ≤ sᶜ.card := by exact_mod_cast r.hidden hu
  rw [external_kernel r.ref r.pos r.lo r.up r.profile]
  simp only [hiddenKernel,sum_mul]
  change (∫ x, ∑ k ∈ sᶜ, ∑ l ∈ sᶜ, Y k l x ∂F.prob) / _ = Z
  rw [integral_finsetSum _ (fun k hk => integrable_finsetSum _ (j k hk))]
  have y (k) (hk : k ∈ sᶜ) : (∫ x, ∑ l ∈ sᶜ, Y k l x ∂F.prob) =
      (sᶜ.card - 1 : ℝ) * Z := (integral_finsetSum _ (j k hk)).trans (c k hk)
  rw [sum_congr rfl y,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by linarith) (by linarith))

end Placement

end KacLandau.Hierarchy.SpatialRows
end

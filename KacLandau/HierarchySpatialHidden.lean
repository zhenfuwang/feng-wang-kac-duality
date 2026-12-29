import KacLandau.HierarchySpatialMixed

/-! # Single and double hidden-label contractions -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem transport_mul (he : Function.Injective e) {b : Fin R → Fin N} (hb : Function.Injective b)
    (v : ∀ r ∈ u, b r = e r) {w : Labels R} (j : u ⊆ w)
    (l : ∀ r ∈ u, H (e r) = G r) (a : ∀ r ∈ w, r ∉ u → G r = P)
    (sym : ∀ (ρ : Perm N) x, W (x ∘ ρ) = W x)
    (V : Config N → ℝ) (Z : Config R → ℝ) (i : Integrable V (product (mix H (u.image e) P)).prob)
    (lift : ∀ x y, V (draw b w x y) = Z x) :
    (∫ z, V z * W z ∂(product (mix H (u.image e) P)).prob) =
      pair (fun x => product G x * Z x) (view P W e w) := by
  obtain ⟨s,r⟩ := relabel hb v j l a
  have d : Integrable (fun z => V z * W z)
      (product (mix (mix H (u.image e) P) (w.image b) P)).prob := by
    rw [s]
    exact W.mul i
  rw [view_change he hb sym,pair]
  simp only [mul_assoc,← PDF.expect]
  conv_lhs => rw [← s]
  refine transport hb r d (w := fun x y => Z x * W (draw b w x y))
    (fun x y => by rw [lift]) _ (fun x => ?_)
  rw [integral_const_mul]
  rfl

theorem score_sum (h : Reference γ f a) (ht : 0 < t) (s : Labels N) (H : Factors N)
    (x : Config N) :
    mixedDot H s (f t) (a t) x =
      ∑ k ∈ sᶜ, product (mix H s (f t)) x * score (f t) (a t) (x k) := by
  let G := mix H s (f t)
  unfold mixedDot
  rw [← sum_add_sum_compl s]
  have z : ∀ i ∈ s, (∏ j ∈ univ.erase i, G j (x j)) *
      (if i ∈ s then 0 else a t (x i)) = 0 := fun i hi => by simp [hi]
  rw [sum_eq_zero z,zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (mem_compl.mp hi)]
  change (∏ j ∈ univ.erase i, G j (x j)) * _ =
    (∏ j, G j (x j)) * score (f t) (a t) (x i)
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,
    show G i = f t from ite_eq_right (mem_compl.mp hi),h.supp ht]

theorem single_int (h : Reference γ f a) (ht : 0 < t) (hp : G p = f t) :
    Integrable (fun x : Config R => score (f t) (a t) (x p)) (product G).prob := by
  simpa only [Function.comp_def] using
    (single_mp hp).integrable_comp_of_integrable (score_int h ht)

theorem double_int (h : Reference γ f a) (ht : 0 < t) (lo : -3 ≤ γ) (up : γ ≤ 1)
    (hp : G p = f t) (hq : G q = f t) (ne : p ≠ q) :
    Integrable (fun x : Config R => directedKernel γ (f t) (a t) (x p,x q)) (product G).prob := by
  simpa only [Function.comp_def] using
    (double_mp hp hq ne).integrable_comp_of_integrable (kernel_int h ht lo up)

namespace Placement

variable (r : Placement γ t f a p q S G H W e)
include r
local notation "E" => entries (weightAt γ (f t) (a t) G p q) (f t) W e
local notation "A" => L γ H (f t) W
local notation "D₀" => D H (f t) (a t) W

theorem time_entry (hu : u ⊆ S) {k : Fin N} (hk : k ∈ (u.image e)ᶜ) :
    (∫ x, score (f t) (a t) (x k) * W x ∂(product (mix H (u.image e) (f t))).prob) =
      E .score (insert p u) := by
  obtain ⟨b,hb,bp,y⟩ := place_one r.inj (mt (@hu p) r.left) hk
  have z (v : Fin R) (hv : v ∈ insert p u) (ne : v ∉ u) : G v = f t := by
    rw [(mem_insert.mp hv).resolve_right ne]
    exact r.rest _ r.left
  have t' : mix H (u.image e) (f t) k = f t := ite_eq_right (mem_compl.mp hk)
  refine transport_mul r.inj hb y (subset_insert p u) (fun _ v => r.agree _ (hu v)) z r.sym
    (fun x => score (f t) (a t) (x k)) (fun x => score (f t) (a t) (x p))
    (single_int r.ref r.pos t') ?_
  intro x w
  rw [← bp,drawn hb (mem_insert_self _ _)]

theorem time_block : Match e S (timeBlock D₀) (Rows.one p E) := by
  intro u hu
  let s := u.image e
  let F := product (mix H s (f t))
  let Y (k : Fin N) (x : Config N) := score (f t) (a t) (x k)
  have j (k) (hk : k ∈ sᶜ) : Integrable (Y k) F.prob :=
    single_int r.ref r.pos (show mix H s (f t) k = f t from ite_eq_right (mem_compl.mp hk))
  have n : (sᶜ.card : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (r.hidden hu)).ne'
  have d : D₀ s = ∑ k ∈ sᶜ, ∫ x, Y k x * W x ∂F.prob := by
    rw [D,pair]
    simp_rw [score_sum r.ref r.pos, sum_mul]
    rw [integral_finsetSum _ fun k hk => W.mul (F.expect_int.mp (j k hk))]
    simp [PDF.expect,F,s,Y,mul_assoc]
  change D₀ s / (sᶜ.card : ℝ) = _
  rw [d,sum_congr rfl (fun k hk => r.time_entry hu hk),sum_const,nsmul_eq_mul,Rows.one]
  exact mul_div_cancel_left₀ _ n

end Placement

end KacLandau.Hierarchy.SpatialRows
end

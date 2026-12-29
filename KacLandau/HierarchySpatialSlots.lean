import KacLandau.HierarchySpatialMass
import KacLandau.HierarchySpatialSplit

/-! # Choosing arbitrary hidden particles in the mixed and external blocks -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

structure Placement (γ t : ℝ) (f : Curve) (a : ScalarField) (p q : Fin R) (S : Labels R)
    (G : Factors R) (H : Factors N) (W : Test (Config N)) (e : Fin R → Fin N) : Prop where
  inj : Function.Injective e
  sym : ∀ (ρ : Perm N) x, W (x ∘ ρ) = W x
  ref : Reference γ f a
  pos : 0 < t
  lo : -3 ≤ γ
  up : γ ≤ 1
  left : p ∉ S
  right : q ∉ S
  distinct : p ≠ q
  profile : ∀ r, Profile (H r).val
  agree : ∀ r ∈ S, H (e r) = G r
  rest : ∀ r ∉ S, G r = f t

theorem place_one (he : Function.Injective e) (hh : p ∉ u)
    {k : Fin N} (hk : k ∈ (u.image e)ᶜ) :
    ∃ b : Fin R → Fin N, Function.Injective b ∧ b p = k ∧ ∀ r ∈ u, b r = e r := by
  refine ⟨Equiv.swap (e p) k ∘ e,(Equiv.swap (e p) k).injective.comp he,
    Equiv.swap_apply_left _ _,fun r hr => ?_⟩
  exact Equiv.swap_apply_of_ne_of_ne (he.ne (ne_of_mem_of_not_mem hr hh))
    (ne_of_mem_of_not_mem (mem_image_of_mem e hr) (mem_compl.mp hk))

theorem place_two (he : Function.Injective e) (hp : p ∉ u) (hq : q ∉ u) (d : p ≠ q)
    {k l : Fin N} (hk : k ∈ (u.image e)ᶜ) (hl : l ∈ (u.image e)ᶜ) (ne : k ≠ l) :
    ∃ b : Fin R → Fin N, Function.Injective b ∧ b p = k ∧ b q = l ∧ ∀ r ∈ u, b r = e r := by
  obtain ⟨b,hb,s,y⟩ := place_one he hp hk
  have z : l ∈ ((insert p u).image b)ᶜ := by
    rw [image_insert,s,image_congr y]
    simp [ne.symm,mem_compl.mp hl]
  obtain ⟨c,hc,r,j⟩ := place_one hb (by simp [d.symm,hq] : q ∉ insert p u) z
  exact ⟨c,hc,(j p (mem_insert_self _ _)).trans s,r,fun i hi =>
    (j i (mem_insert_of_mem hi)).trans (y _ hi)⟩

theorem relabel {b : Fin R → Fin N} (hb : Function.Injective b)
    (v : ∀ r ∈ u, b r = e r) {w : Labels R} (j : u ⊆ w)
    (l : ∀ r ∈ u, H (e r) = G r) (a : ∀ r ∈ w, r ∉ u → G r = P) :
    mix (mix H (u.image e) P) (w.image b) P = mix H (u.image e) P ∧
    ∀ r ∈ w, mix H (u.image e) P (b r) = G r := by
  have m : u.image e = u.image b := image_congr (fun i hi => (v i hi).symm)
  constructor
  · have d : u.image e ⊆ w.image b := by rw [m]; exact image_mono b j
    funext i
    by_cases x : i ∈ u.image e
    · simp [mix,x,d x]
    simp [mix,x]
  intro r hr
  rw [mix,m]
  by_cases k : r ∈ u
  · rw [ite_eq_left (mem_image_of_mem b k),v r k,l r k]
  rw [ite_eq_right (mt (hb.mem_finset_image).mp k),a _ hr k]

namespace Placement
variable (r : Placement γ t f a p q S G H W e)
include r

theorem smooth (i) : Profile (G i).val := by
  by_cases b : i ∈ S
  · rw [← r.agree i b]
    exact r.profile _
  rw [r.rest i b]
  exact r.ref.profile r.pos

theorem mixed_smooth (s : Labels N) (i) : Profile (mix H s (f t) i).val := by
  unfold mix
  split
  · exact r.profile _
  exact r.ref.profile r.pos

theorem hidden (hu : u ⊆ S) : 2 ≤ (u.image e)ᶜ.card := by
  have a : e p ∉ u.image e := mt r.inj.mem_finset_image.mp (mt (@hu p) r.left)
  have b : e q ∉ u.image e := mt r.inj.mem_finset_image.mp (mt (@hu q) r.right)
  exact one_lt_card.mpr ⟨_,mem_compl.mpr a,_,mem_compl.mpr b,r.inj.ne r.distinct⟩

end Placement

end KacLandau.Hierarchy.SpatialRows
end

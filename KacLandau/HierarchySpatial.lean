import KacLandau.HierarchySpatialTable
import KacLandau.HierarchyPatchIdentity

/-! # The tested finite hierarchy of Lemma 4.2

All nine equalities in the split are proved at each positive time, for
every symmetric bounded dual test. They hold at every particle number
large enough to contain the chosen slots, including the hidden pair. -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.Hierarchy.Bridge
open SpatialRows Rows Duality

theorem prefix_image {n R N : ℕ} (b : n ≤ R) (h : R ≤ N) :
    (prefixSet n R).image (Fin.castLE h) = prefixSet n N := by
  simp only [prefixSet,b,b.trans h,↓reduceDIte,image_image]
  rfl

theorem rows_congr {R : ℕ} (f : Curve) (J : Weights R) (p q : Fin R) (S : Labels R)
    (v w : Levels) (t : ℝ) (h : ∀ n, v n t = w n t) :
    contractions f J p q S v t = contractions f J p q S w t := by
  unfold contractions
  apply congrArg (termsOf p q S)
  funext l u
  unfold onSlice
  rw [h]

theorem identify_rows {γ B t : ℝ} {f : Curve} {a : ScalarField}
    {W : ∀ N, ℝ → Test (Config N)} {k R N : ℕ} {p q : Fin R} {S : Labels R}
    {U : ℝ → Config R → ℝ} :
    unnormalize k B (contractions f (Rows.adjoint γ f a p q U) p q S
        (unscaled f (physical k B W) N)) t =
      fun i => (2 * B^k)⁻¹ * contractions f (Rows.adjoint γ f a p q U) p q S
        (fun n _ => Compactness.projected (f t).prob (signed k B (W N t)) n) t i := by
  have j : contractions f (Rows.adjoint γ f a p q U) p q S
      (unscaled f (physical k B W) N) t =
      contractions f (Rows.adjoint γ f a p q U) p q S
        (fun n _ => Compactness.projected (f t).prob (signed k B (W N t)) n) t := by
    exact rows_congr _ _ _ _ _ _ _ _ (fun _ => rfl)
  funext i
  unfold unnormalize
  rw [j]

theorem from_placement {γ B t : ℝ} {f : Curve} {a : ScalarField}
    {W : ∀ N, ℝ → Test (Config N)} {k R N : ℕ} {p q : Fin R} {S : Labels R}
    {U : ℝ → Config R → ℝ} {G : Factors R} {H : Factors N} {e : Fin R → Fin N}
    (x : Placement γ t f a p q S G H (W N t) e) (l : R ≤ N)
    (c : ContDiff ℝ 2 (U t)) (y : ∀ z, U t z * (f t).tensor R z = product G z)
    (bp : 0 < B) :
    Contractions γ H (W N) f a (S.image e) t
      (unnormalize k B (contractions f (Rows.adjoint γ f a p q U) p q S
        (unscaled f (physical k B W) N)) t) := by
  rw [identify_rows]
  exact x.split (U := U) l c y k bp

theorem spatial_identity {γ B : ℝ} {f : Curve} {a : ScalarField}
    {W : ∀ N, ℝ → Test (Config N)} {k : ℕ} :
    PatchIdentity γ f a W k B := by
  intro R N p q S t h lo hi ht bp hp hq d s l sy g P m b U c y
  let G := mix (extend g P R) S (f t)
  let H := extend g P N
  let e := Fin.castLE l
  have x : Placement γ t f a p q S G H (W N t) e := by
    refine ⟨Fin.castLE_injective l,sy,h,ht,lo,hi,hp,hq,d,?_,?_,?_⟩
    · intro i
      unfold H extend
      split
      · exact m _
      exact b
    · intro i u
      simp only [G,mix,ite_eq_left u]
      rfl
    intro i u
    exact ite_eq_right u
  have pref : S.image e = prefixSet S.card N := by
    exact (congrArg (image e) s).trans (prefix_image (card_finset_fin_le S) l)
  rw [← pref]
  exact from_placement (U := U) x l (c.smooth _ ht) y bp

end KacLandau.Hierarchy.Bridge
end

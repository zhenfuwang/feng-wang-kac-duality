import KacLandau.HierarchyIdentifyLabels

/-! # Selection of two velocities and spectator labels -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

def select {n : ℕ} (p q : Fin R) (e : Fin n → Fin R) (x : Config R) :=
  ((x p,x q),x ∘ e)

theorem select_mp {e : Fin n → Fin R} (P : PDF Velocity)
    (he : Function.Injective e) (hp : ∀ i, e i ≠ p) (hq : ∀ i, e i ≠ q) (ne : p ≠ q) :
    MeasurePreserving (select p q e) (law R P.prob) ((P.prob.prod P.prob).prod (law n P.prob)) := by
  have r : ∀ j, (Fin.cons q e : Fin (n+1) → Fin R) j ≠ p := by
    intro j
    cases j using Fin.cases <;> simp [hp,ne.symm]
  have a := mp_block P.prob (cons_inj (cons_inj he hq) r)
  have b := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => P.prob) 0).comp a
  have c := ((MeasurePreserving.id P.prob).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P.prob) 0)).comp b
  have h := (measurePreserving_prodAssoc P.prob P.prob (law n P.prob)).symm.comp c
  convert h using 1
  funext x
  apply Prod.ext
  · apply Prod.ext
    · change x p = x ((Fin.cons p (Fin.cons q e) : Fin (n+2) → Fin R) 0)
      simp
    change x q = x ((Fin.cons p (Fin.cons q e) : Fin (n+2) → Fin R) ((0 : Fin (n+2)).succAbove 0))
    simp
  funext j
  change x (e j) = x ((Fin.cons p (Fin.cons q e) : Fin (n+2) → Fin R)
    ((0 : Fin (n+2)).succAbove ((0 : Fin (n+1)).succAbove j)))
  simp

theorem shift_view (s : Rows.SymmetricSlice (v (n+1) t))
    (he : Function.Injective e) (hp : ∀ i, e i ≠ p)
    (eq : S = Finset.univ.image e) (i : Fin (n+1)) (x : Config R) :
    let U := insert p (S.erase (e i))
    v U.card t (x ∘ Rows.slot U) =
      v (n+1) t (prependVelocity (x p) ((x ∘ e) ∘ i.succAbove)) := by
  let b := e ∘ i.succAbove
  have r : Function.Injective b := he.comp Fin.succAbove_right_injective
  have a := cons_inj r (p := p) (fun _ => hp _)
  have l : insert p (S.erase (e i)) = Finset.univ.image (Fin.cons p b : Fin (n+1) → Fin R) := by
    rw [cons_image,eq,succ_image he]
  exact (relabel s a l x).trans (congrArg (v (n+1) t) (comp_cons p b x))

theorem higher_view (s : Rows.SymmetricSlice (v (n+2) t)) {e : Fin n → Fin R}
    (he : Function.Injective e) (hp : ∀ i, e i ≠ p) (hq : ∀ i, e i ≠ q) (ne : p ≠ q)
    (eq : S = Finset.univ.image e) (x : Config R) :
    let U := insert p (insert q S)
    v U.card t (x ∘ Rows.slot U) =
      v (n+2) t (prependVelocity (x p) (prependVelocity (x q) (x ∘ e))) := by
  have r : ∀ j, (Fin.cons q e : Fin (n+1) → Fin R) j ≠ p := by
    intro j
    cases j using Fin.cases <;> simp [hp,ne.symm]
  have a := cons_inj (cons_inj he hq) r
  have l : insert p (insert q S) =
      Finset.univ.image (Fin.cons p (Fin.cons q e) : Fin (n+2) → Fin R) := by
    rw [cons_image,cons_image,eq]
  dsimp only
  rw [relabel s a l,comp_cons,comp_cons]

end KacLandau.Hierarchy.Exchange.Identify
end

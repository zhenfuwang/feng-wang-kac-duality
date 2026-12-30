import KacLandau.HierarchyIdentifyEquation

/-! # Ordered evaluation of a symmetric slice -/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

open Rows

theorem permute {z : Config n → ℝ} (h : SymmetricSlice z) (σ : Equiv.Perm (Fin n))
    (x : Config n) : z (x ∘ σ) = z x := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ ih => exact (h.swap i j (x ∘ σ)).trans ih

theorem relabel (s : SymmetricSlice (v n t)) {b : Fin n → Fin R}
    (r : Function.Injective b) (e : S = Finset.univ.image b) (x : Config R) :
    v S.card t (x ∘ Rows.slot S) = v n t (x ∘ b) := by
  have l : S.card = n := by rw [e,card_image_of_injective _ r,card_univ,Fintype.card_fin]
  subst n
  let a (j : Fin S.card) : S := ⟨b j, e.symm ▸ mem_image_of_mem _ (mem_univ _)⟩
  have y : Function.Injective a := fun _ _ h => r (congrArg Subtype.val h)
  let z := (S.orderIsoOfFin rfl).symm ∘ a
  have u : Function.Injective z := (S.orderIsoOfFin rfl).symm.injective.comp y
  let σ := Equiv.ofBijective z (Fintype.bijective_iff_injective_and_card z |>.mpr ⟨u,rfl⟩)
  have eq : (x ∘ Rows.slot S) ∘ σ = x ∘ b := by
    funext j
    change x (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm (a j))).val = _
    rw [OrderIso.apply_symm_apply]
    rfl
  rw [← eq,permute s]

theorem cons_inj {b : Fin n → Fin R} (h : Function.Injective b)
    (r : ∀ i, b i ≠ p) : Function.Injective (Fin.cons p b : Fin (n+1) → Fin R) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h.eq_iff,r,Ne.symm (r _)]

theorem cons_image (p : Fin R) (b : Fin n → Fin R) :
    Finset.univ.image (Fin.cons p b : Fin (n+1) → Fin R) = insert p (Finset.univ.image b) := by
  ext j
  simp only [mem_image,mem_insert,mem_univ,true_and]
  constructor
  · rintro ⟨k,rfl⟩
    cases k using Fin.cases <;> simp
  rintro (rfl|⟨l,rfl⟩)
  · exact ⟨0,Fin.cons_zero _ _⟩
  exact ⟨l.succ,Fin.cons_succ _ _ _⟩

theorem succ_image (h : Function.Injective e) (i : Fin (n+1)) :
    Finset.univ.image (e ∘ i.succAbove) = (Finset.univ.image e).erase (e i) := by
  rw [← image_image,← image_erase h]
  congr 1
  ext j
  simp only [mem_image,mem_univ,mem_erase,true_and,and_true]
  exact ⟨by rintro ⟨k,rfl⟩; exact i.succAbove_ne k,Fin.exists_succAbove_eq⟩

theorem prepend_cons (r : Velocity) (x : Config n) :
    prependVelocity r x = Fin.cons r x := by
  change Fin.insertNth (α := fun _ => Velocity) (0 : Fin (n+1)) r x = _
  rw [Fin.insertNth_zero]
  simp

theorem comp_cons (p : Fin R) (b : Fin n → Fin R) (x : Config R) :
    x ∘ (Fin.cons p b : Fin (n+1) → Fin R) = prependVelocity (x p) (x ∘ b) := by
  rw [prepend_cons]
  funext j
  cases j using Fin.cases <;> simp

theorem last_shift (s : SymmetricSlice u) (Z : Config (n+1)) :
    u (place (Fin.last n) Z) = u Z := by
  let j := Fin.last n
  let σ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin (n+1)) j).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin (n+1)) 0 id)
  have y : Function.Injective σ := by
    change Function.Injective (Fin.insertNth (α := fun _ => Fin (n+1)) j (0 : Fin (n+1)) ((0 : Fin (n+1)).succAbove))
    intro k l
    cases k using Fin.succAboveCases j <;> cases l using Fin.succAboveCases j
    · exact fun _ => rfl
    · simp [Ne.symm (Fin.succ_ne_zero _)]
    · simp
    · simp [Fin.succAbove_right_injective.eq_iff]
  have q : place j Z = Z ∘ σ := by
    funext k
    change Fin.insertNth (α := fun _ => Velocity) j (Z 0) (Z ∘ (0 : Fin (n+1)).succAbove) k =
      Z (Fin.insertNth (α := fun _ => Fin (n+1)) j (0 : Fin (n+1)) ((0 : Fin (n+1)).succAbove) k)
    cases k using Fin.succAboveCases j <;> simp
  rw [show place (Fin.last n) Z = Z ∘ σ from q]
  exact permute s (Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨y,rfl⟩)) Z

end KacLandau.Hierarchy.Exchange.Identify
end

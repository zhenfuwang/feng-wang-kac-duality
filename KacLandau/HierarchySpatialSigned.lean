import KacLandau.HierarchySpatialExternal

/-! # The projected signed cumulant as an alternating sum of spatial integrals -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

open Duality Compactness

theorem projected_pad (he : Function.Injective e) (h : R ≤ N)
    {v : Config N → ℝ} (m : Measurable v) (sy : ∀ (σ : Perm N) x, v (x ∘ σ) = v x)
    (u : Labels R) (x : Config R) :
    projected P.prob v u.card (x ∘ Rows.slot u) = cumulant P.prob v (u.image e) (pad e x) := by
  have l : u.card ≤ N := (card_finset_fin_le u).trans h
  obtain ⟨σ,b⟩ := perm_extends (Fin.castLE_injective l) (he.comp (Rows.slot_inj u))
  have y : (pad e x ∘ σ) ∘ Fin.castLE l = x ∘ Rows.slot u := by
    funext i
    simp only [Function.comp_apply,b,pad_apply he]
  have z : univ.image (Rows.slot u) = u := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨r,_,rfl⟩
      exact (u.orderIsoOfFin rfl r).property
    intro hi
    exact ⟨(u.orderIsoOfFin rfl).symm ⟨i,hi⟩,mem_univ _,by simp [Rows.slot]⟩
  have a : (univ.image (Fin.castLE l)).image σ = u.image e := by
    rw [image_image,show σ ∘ Fin.castLE l = e ∘ Rows.slot u from funext b,← image_image,z]
  rw [← y,projected_comp _ l,← equivariant P.prob m sy σ,a]

theorem signed_integral (D : Config R → ℝ) (j : Integrable D) (z : (∫ x, D x) = 0)
    (P : PDF Velocity) (W : Test (Config N)) (e : Fin R → Fin N) (u : Labels R)
    (B : ℝ) (k : ℕ) :
    Integrable (fun x => D x * marginal P.prob (signed k B W) (u.image e) (pad e x)) ∧
    (∫ x, D x * marginal P.prob (signed k B W) (u.image e) (pad e x)) =
      2 * B^k * pair D (view P W e u) := by
  let c := 2 * B^k
  have s (x : Config R) :
      D x * marginal P.prob (signed k B W) (u.image e) (pad e x) =
      c * (D x * view P W e u x) - D x * B^k := by
    have i : Integrable (fun y => W (splice (u.image e) (pad e x) y)) (law N P.prob) :=
      (W.comp ((mp_splice P.prob (u.image e)).measurable.comp
        (measurable_const.prodMk measurable_id))).integrable _
    simp only [view,marginal,signed,integral_sub (i.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul,c]
    ring
  have a := ((view P W e u).mul j).const_mul c
  have b := j.mul_const (B^k)
  simp_rw [s]
  exact ⟨a.sub b, by rw [integral_sub a b,integral_const_mul,integral_mul_const,z,zero_mul,sub_zero]; rfl⟩

theorem signed_table (D : Kind R → Config R → ℝ) (j : ∀ l, Integrable (D l))
    (z : ∀ l, (∫ x, D l x) = 0) (he : Function.Injective e) (h : R ≤ N)
    (sy : ∀ (σ : Perm N) x, W (x ∘ σ) = W x)
    (P : PDF Velocity) (B : ℝ) (k : ℕ) (l : Kind R) (u : Labels R) :
    (∫ x, D l x * projected P.prob (signed k B W) u.card (x ∘ Rows.slot u)) =
      2 * B^k * Rows.diff (entries D P W e) l u := by
  have m : Measurable (signed k B W) := (measurable_const.mul W.meas).sub measurable_const
  have y (σ : Perm N) (x) : signed k B W (x ∘ σ) = signed k B W x := by simp [signed,sy]
  have b (x) : projected P.prob (signed k B W) u.card (x ∘ Rows.slot u) = contrast
      (fun v => marginal P.prob (signed k B W) (v.image e) (pad e x)) u := by
    rw [projected_pad he h m y,cumulant,contrast,powerset_image,
      sum_image (image_injective he).injOn]
    simp only [card_image_of_injective _ he,contrast]
  have a := signed_integral _ (j l) (z l) P W e
  simp only [b,contrast,Rows.diff,entries,mul_sum,mul_left_comm (D l _)]
  rw [integral_finsetSum _ fun v _ => ((a v B k).1).const_mul _]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_const_mul,(a v B k).2,mul_left_comm]

end KacLandau.Hierarchy.SpatialRows
end

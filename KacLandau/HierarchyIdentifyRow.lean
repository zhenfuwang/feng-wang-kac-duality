import KacLandau.HierarchyIdentifyOuter
import KacLandau.HierarchyIdentifyDiagonal

/-! # Identification of the four surviving contractions on bounded slices -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {U : ℝ → Config R → ℝ}
namespace Row
variable (r : Row γ t f a g e S p q U)
include r

theorem keep (h : Positive f a) (s : Rows.SymmetricSlice (v (n+1) t)) (i : Fin (n+1)) :
    table γ f a p q U v t (.edge (e i) p) S =
      ∫ x, v (n+1) t x * point γ (f t) (product g).val i x := by
  have j := bounded_mem s.meas s.bound (f t)
  have y := edge_ae (q := q) r.ref r.pos r.density r.prof r.compact r.injective r.excludes
    r.test r.smooth i
  have k := kernel_int (r.ref.spatial r.pos) r.prof r.injective r.excludes i y (r.bound i)
  have a (x : Config R) : v S.card t (x ∘ Rows.slot S) =
      rightVal (v (n+1) t ∘ place i) (sample p e i x) := by
    rw [relabel s r.injective r.enumerated]
    simp only [rightVal,sample,Function.comp_apply,place_insert]
    exact (congrArg (v (n+1) t) (Fin.insertNth_self_removeNth i (x ∘ e))).symm
  obtain ⟨b,c⟩ := sampled_int r.injective r.excludes i y k
    (right_lp (j.comp_measurePreserving (place_mp (f t) i)))
    (A := s.bound.choose) (fun _ => s.bound.choose_spec _) a
  exact c.trans (keep_integral h r.pos (r.ref.spatial r.pos) r.prof r.compact i s.meas j b)

theorem shift (s : Rows.SymmetricSlice (v (n+1) t)) (i : Fin (n+1)) :
    table γ f a p q U v t (.edge (e i) p) (insert p (S.erase (e i))) =
      samePair (f t).prob (directedRatio γ (f t)) (v (n+1) t ∘ place (Fin.last n))
        (quotient (f t) g ∘ place i) -
      bilinear γ (f t) (v (n+1) t ∘ place (Fin.last n)) (quotient (f t) g ∘ place i) := by
  obtain ⟨_,_,d⟩ := r.nice
  have j := (bounded_mem s.meas s.bound (f t)).comp_measurePreserving (place_mp (f t) (Fin.last n))
  have y := edge_ae (q := q) r.ref r.pos r.density r.prof r.compact r.injective r.excludes
    r.test r.smooth i
  have k := kernel_int (r.ref.spatial r.pos) r.prof r.injective r.excludes i y (r.bound i)
  let D := insert p (S.erase (e i))
  have a (x : Config R) : v D.card t (x ∘ Rows.slot D) =
      leftVal (v (n+1) t ∘ place (Fin.last n)) (sample p e i x) := by
    rw [shift_view s r.injective r.excludes r.enumerated i]
    simp only [leftVal,sample,Function.comp_apply,last_shift s]
  obtain ⟨b,c⟩ := sampled_int r.injective r.excludes i y k (left_lp j)
    (A := s.bound.choose) (fun _ => s.bound.choose_spec _) a
  exact c.trans (shift_integral r.density (r.ref.spatial r.pos) d
    r.prof r.compact i (s.meas.comp (place_mp (f t) _).measurable) j b)

theorem rate (h : Positive f a) (s : Rows.SymmetricSlice (v (n+1) t))
    (d : Rows.SymmetricSlice (v (n+1+2) t)) :
    Scaling.limiting S.card (Rows.termsOf p q S (table γ f a p q U v t)) =
      Physical.functional γ f a v n t (quotient (f t) g) -
        localRate γ (f t) (product g).val (v (n+1) t) := by
  have card : S.card = n+1 := by
    rw [r.enumerated,Finset.card_image_of_injective _ r.injective,card_univ,Fintype.card_fin]
  have E (F : Fin R → ℝ) : ∑ j ∈ S, F j = ∑ i, F (e i) := by
    rw [r.enumerated,sum_image r.injective.injOn]
  simp only [Scaling.limiting,Rows.termsOf,Rows.shift,Rows.keep,Rows.two,down,Rows.one,card,
    E,r.shift s,r.keep h s,r.higher d,r.score s,Physical.functional,Exchange.source,single,localRate,
    sum_add_distrib,sum_sub_distrib]
  ring

end Row

end KacLandau.Hierarchy.Exchange.Identify
end

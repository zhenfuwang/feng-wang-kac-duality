import KacLandau.HierarchyIdentifyAdjoint
import KacLandau.HierarchyIdentifyShift

/-! # The ordered kernel and score rows with two external labels -/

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

structure LabelsAt (e : Fin (n+1) → Fin R) (S : Labels R) (p q : Fin R) : Prop where
  enumerated : S = Finset.univ.image e
  injective : Function.Injective e
  excludes : ∀ j, e j ≠ p
  other : ∀ j, e j ≠ q
  distinct : p ≠ q

structure Row (γ t : ℝ) (f : Curve) (a : ScalarField) (g : Factors (n+1))
    (e : Fin (n+1) → Fin R) (S : Labels R) (p q : Fin R) (U : ℝ → Config R → ℝ) : Prop
    extends LabelsAt e S p q where
  ref : Reference γ f a
  pos : 0 < t
  density : ∀ y, 0 < f t y
  prof : ∀ j, Profile (g j).val
  compact : ∀ j, HasCompactSupport (g j).val
  test : ∀ x, U t x = quotient (f t) g (x ∘ e)
  smooth : ContDiff ℝ 2 (U t)
  bound : ∀ i, Integrable (Rows.adjoint γ f a p q U (.edge (e i) p) t) (law R (f t).prob)
  nice : ∃ M L, Good γ M L (f t) (a t)

abbrev table (γ : ℝ) (f : Curve) (a : ScalarField) (p q : Fin R) (U : ℝ → Config R → ℝ)
    (v : Levels) (t : ℝ) := Rows.onSlice f (Rows.adjoint γ f a p q U) v t

namespace Row
variable (r : Row γ t f a g e S p q U)
include r

theorem score (s : Rows.SymmetricSlice (v (n+1) t)) (i : Fin (n+1)) :
    table γ f a p q U v t .score (insert p (S.erase (e i))) =
      samePair (f t).prob (first (f t) (a t)) (v (n+1) t ∘ place (Fin.last n))
        (quotient (f t) g ∘ place i) := by
  obtain ⟨_,_,c⟩ := r.nice
  have j := regular (r.ref.spatial r.pos) r.density r.prof r.compact i
  have b := (bounded_mem s.meas s.bound (f t)).comp_measurePreserving (place_mp (f t) (Fin.last n))
  obtain ⟨l,y⟩ := same_flat c.one b j.1 j.2.1
  rw [y,← mp_int (sampling (f t) r.injective r.excludes i) l]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Rows.adjoint,r.test,leftVal,rightVal,sample,Function.comp_apply,last_shift s,first]
  rw [place_insert]
  have q : i.insertNth ((x ∘ e) i) ((x ∘ e) ∘ i.succAbove) = x ∘ e :=
    Fin.insertNth_self_removeNth i (x ∘ e)
  rw [show i.insertNth (x (e i)) ((x ∘ e) ∘ i.succAbove) = x ∘ e from q,
    shift_view s r.injective r.excludes r.enumerated]

theorem higher (s : Rows.SymmetricSlice (v (n+1+2) t)) :
    table γ f a p q U v t .kernel (insert p (insert q S)) =
      higherLevel (f t).prob (directedKernel γ (f t) (a t)) (quotient (f t) g)
        (v (n+1+2) t ∘ lastTwo (n+1)) := by
  obtain ⟨_,_,c⟩ := r.nice
  obtain ⟨m,b⟩ := quotient_bound (r.ref.profile r.pos) r.density r.prof r.compact
  have j := (bounded_mem s.meas s.bound (f t)).comp_measurePreserving (lastTwo_mp (f t) (n+1))
  obtain ⟨l,y⟩ := higher_flat c.interaction j m b
  rw [y,← mp_int (select_mp (f t) r.injective r.excludes r.other r.distinct) l]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Rows.adjoint,r.test,upperVal,select,Function.comp_apply,lastTwo,last_shift s]
  rw [higher_view s r.injective r.excludes r.other r.distinct r.enumerated]

end Row

end KacLandau.Hierarchy.Exchange.Identify
end

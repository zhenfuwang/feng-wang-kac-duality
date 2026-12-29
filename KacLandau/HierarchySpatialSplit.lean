import KacLandau.HierarchySpatialSample

/-! # Stability of the fourteen-term split under relabelling and scaling -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

open Scaling

def Match (e : Fin R → Fin N) (S : Labels R) (A : Table N) (B : Table R) :=
  ∀ u ⊆ S, A (u.image e) = B u

theorem Match.alt {A : Table N} {B : Table R} (m : Match e S A B)
    (he : Function.Injective e) : Match e S (contrast A) (contrast B) := by
  intro u hu
  unfold contrast
  rw [powerset_image, sum_image (image_injective he).injOn]
  refine sum_congr rfl fun v hv => ?_
  rw [card_image_of_injective _ he,card_image_of_injective _ he,m v ((mem_powerset.mp hv).trans hu)]

theorem Match.lower {A : Table N} {B : Table R} (m : Match e S A B)
    (he : Function.Injective e) : Match e S (down A) (down B) := by
  intro u hu
  rw [down,down,sum_image he.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [← image_erase he,m _ ((erase_subset _ _).trans hu)]

theorem transfer {A B V Q : Table N} {a b v w : Table R} {r : Scaling.Term → ℝ}
    (he : Function.Injective e)
    (i : Match e S A a) (j : Match e S B b) (k : Match e S V v) (l : Match e S Q w)
    (x : Split (contrast a) (contrast b) (contrast v) (contrast w) S r) :
    Split (contrast A) (contrast B) (contrast V) (contrast Q) (S.image e) r := by
  have z := Subset.refl S
  exact ⟨(i.alt he _ z).trans x.inner,(j.alt he _ z).trans x.mixed,
    ((j.alt he).lower he _ z).trans x.mixedDrop,
    (k.alt he _ z).trans x.interaction,((k.alt he).lower he _ z).trans x.interactionDrop,
    (((k.alt he).lower he).lower he _ z).trans x.interactionDropTwo,
    (l.alt he _ z).trans x.transport,((l.alt he).lower he _ z).trans x.transportDrop,
    (((l.alt he).lower he).lower he _ z).trans x.transportDropTwo⟩

theorem terms_smul (r : ℝ) (p q : Fin R) (S : Labels R) (E : Data R) (l : Term) :
    termsOf p q S (fun k v => r * E k v) l = r * termsOf p q S E l := by
  cases l <;> simp only [termsOf,Rows.inner,Rows.outer,Rows.drop,Rows.shift,Rows.keep,
    Rows.one,Rows.two,down,mul_add,mul_sum,← mul_div_assoc]

end KacLandau.Hierarchy.SpatialRows
end

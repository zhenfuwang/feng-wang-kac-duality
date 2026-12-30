import KacLandau.HierarchyIdentifyEdge
import KacLandau.HierarchyIdentifySelect

/-! # Products of weighted fields in the surviving contractions -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {V : Velocity × Velocity → ℝ}

abbrev measure (P : PDF Velocity) (n : ℕ) : Measure (Sample n) :=
  (P.prob.prod P.prob).prod (law n P.prob)

def leftVal (u : Config (n+1) → ℝ) (z : Sample n) := u (prependVelocity z.1.1 z.2)
def rightVal (w : Config (n+1) → ℝ) (z : Sample n) := w (prependVelocity z.1.2 z.2)
def upperVal {n : ℕ} (d : Config (n+2) → ℝ) (z : Sample n) :=
  d (prependVelocity z.1.1 (prependVelocity z.1.2 z.2))

theorem left_lp (i : MemLp u 2 (law (n+1) P.prob)) : MemLp (leftVal u) 2 (measure P n) :=
  (i.comp_measurePreserving (mp_insert P.prob n)).comp_measurePreserving
    (measurePreserving_fst.prod (MeasurePreserving.id _))

theorem right_lp (i : MemLp w 2 (law (n+1) P.prob)) : MemLp (rightVal w) 2 (measure P n) :=
  (i.comp_measurePreserving (mp_insert P.prob n)).comp_measurePreserving
    (measurePreserving_snd.prod (MeasurePreserving.id _))

theorem pair_int {a z : Sample n → ℝ} (h : MemLp V 2 (P.prob.prod P.prob))
    (i : MemLp a 2 (measure P n)) (j : MemLp z 2 (measure P n))
    (b : ∃ B, ∀ x, |z x| ≤ B) :
    Integrable (fun y => a y * (z y * V y.1)) (measure P n) := by
  obtain ⟨B,b⟩ := b
  have r : MemLp (fun y : Sample n => V y.1) 2 (measure P n) :=
    h.comp_measurePreserving measurePreserving_fst
  have l : MemLp (fun y : Sample n => z y * V y.1) 2 (measure P n) := by
    refine (r.const_mul B).mono (j.aestronglyMeasurable.mul r.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((b x).trans (le_abs_self _)) (abs_nonneg _)
  exact i.integrable_mul l

theorem same_flat (h : MemLp V 2 (P.prob.prod P.prob))
    (i : MemLp u 2 (law (n+1) P.prob)) (m : Measurable w) (b : ∃ B, ∀ x, |w x| ≤ B) :
    Integrable (fun z => leftVal u z * (rightVal w z * V z.1)) (measure P n) ∧
    samePair P.prob V u w =
      ∫ z, leftVal u z * (rightVal w z * V z.1) ∂measure P n := by
  have j := pair_int h (left_lp i) (right_lp (bounded_mem m b P))
    ⟨_,fun z => b.choose_spec (prependVelocity z.1.2 z.2)⟩
  refine ⟨j,?_⟩
  rw [integral_prod _ j,samePair]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [leftVal,rightVal]; ring)

theorem higher_flat {w : Config n → ℝ} {d : Config (n+2) → ℝ}
    (h : MemLp V 2 (P.prob.prod P.prob)) (i : MemLp d 2 (law (n+2) P.prob))
    (m : Measurable w) (b : ∃ B, ∀ x, |w x| ≤ B) :
    Integrable (fun z : Sample n => upperVal d z * (w z.2 * V z.1)) (measure P n) ∧
    higherLevel P.prob V w d =
      ∫ z : Sample n, upperVal d z * (w z.2 * V z.1) ∂measure P n := by
  have j := pair_int h
    (show MemLp (upperVal d) 2 (measure P n) from i.comp_measurePreserving (mp_insert_two P.prob n))
    (show MemLp (fun z : Sample n => w z.2) 2 (measure P n) from
      (bounded_mem m b P).comp_measurePreserving measurePreserving_snd)
    ⟨_,fun z => b.choose_spec z.2⟩
  refine ⟨j,?_⟩
  rw [integral_prod _ j,higherLevel]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [upperVal]; ring)

def RegularTest (γ : ℝ) (P : PDF Velocity) (w : Config (n+1) → ℝ) :=
  Measurable w ∧ (∃ B, ∀ x, |w x| ≤ B) ∧ ∀ x, Spatial γ (fun y => P y * w (prependVelocity y x))

theorem regular (s : Spatial γ P.val) (h : ∀ y, 0 < P y)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val) (i : Fin (n+1)) :
    RegularTest γ P (quotient P g ∘ place i) := by
  obtain ⟨a,B,c⟩ := quotient_bound s.toProfile h m k
  refine ⟨a.comp (place_mp P i).measurable,⟨B,fun _ => c _⟩,fun x => ?_⟩
  simp only [Function.comp_apply,place_insert,part_eq h]
  exact part_profile s m k i x

end KacLandau.Hierarchy.Exchange.Identify
end

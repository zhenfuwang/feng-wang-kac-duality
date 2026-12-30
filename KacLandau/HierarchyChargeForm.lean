import KacLandau.HierarchyChargeAdjoint

/-! # The continuous extension of the twice integrated exchange term -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}

def split (u : Config (n+1) → ℝ) (z : Config n × Velocity) :=
  u (prependVelocity z.2 z.1)

theorem split_mp (P : PDF Velocity) (n : ℕ) :
    MeasurePreserving (fun z : Config n × Velocity => prependVelocity z.2 z.1)
      ((law n P.prob).prod P.prob) (law (n+1) P.prob) :=
  (mp_insert P.prob n).comp Measure.measurePreserving_swap

def bilinear (γ : ℝ) (P : PDF Velocity) (u w : Config (n+1) → ℝ) :=
  limUnder subnet fun j => ∫ z, -onSlot γ (shrink j) P (split u) z * split w z
    ∂(law n P.prob).prod P.prob

theorem bilinear_test (s : Slice γ M L P) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (b : Measurable w) (j : MemLp w 2 (law (n+1) P.prob)) (c : ∀ x, |w x| ≤ A)
    (p : ∀ x, Spatial γ (fun y => P y * w (prependVelocity y x))) :
    bilinear γ P u w = ∫ z, split u z * against γ P (split w) z
      ∂(law n P.prob).prod P.prob := by
  have r := split_mp P n
  exact ((tested_limit s (m.comp r.measurable) (i.comp_measurePreserving r)
    (b.comp r.measurable) (j.comp_measurePreserving r)
    (fun z => c (prependVelocity z.2 z.1)) p).mono_left subnet_le).limUnder_eq

theorem bilinear_bound (s : Slice γ M L P) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (j : MemLp w 2 (law (n+1) P.prob)) (l : normSq P.prob w ≤ normSq P.prob u) :
    |bilinear γ P u w| ≤ price M L * normSq P.prob u := by
  have r := split_mp P n
  have k : MemLp (split w) 2 ((law n P.prob).prod P.prob) := j.comp_measurePreserving r
  have y : MemLp (split u) 2 ((law n P.prob).prod P.prob) := i.comp_measurePreserving r
  have b (z : ℕ) : |∫ x, -onSlot γ (shrink z) P (split u) x * split w x
      ∂(law n P.prob).prod P.prob| ≤ price M L * normSq P.prob u := by
    obtain ⟨o,q⟩ := slot_schur s (u := split u) (ε := shrink z) ⟨shrink_pos z,shrink_le z⟩ (m.comp r.measurable) y
    have a := Frame.pairing_bound o.neg k
    simp only [Pi.neg_apply,neg_sq] at a
    refine a.trans ((mul_le_mul (Real.sqrt_le_sqrt q)
      (Real.sqrt_le_sqrt ((mp_int r j.integrable_sq).le.trans l))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [show (∫ x, split u x ^ 2 ∂(law n P.prob).prod P.prob) = normSq P.prob u from
      mp_int r i.integrable_sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (price_nn s),
      mul_assoc,Real.mul_self_sqrt (show 0 ≤ normSq P.prob u from integral_nonneg fun _ => sq_nonneg _)]
  exact le_of_tendsto' (bounded_subnet b).abs b

end KacLandau.Hierarchy.Exchange
end

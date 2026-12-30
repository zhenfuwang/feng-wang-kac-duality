import KacLandau.HierarchyChargeZero

/-! # Operator norms for the distributional forcing -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


theorem bilinear_norm (s : Slice γ M L P) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (j : MemLp w 2 (law (n+1) P.prob)) :
    |bilinear γ P u w| ≤ price M L * (√(normSq P.prob u) * √(normSq P.prob w)) := by
  have r := split_mp P n
  have k : MemLp (split w) 2 ((law n P.prob).prod P.prob) := j.comp_measurePreserving r
  have y : MemLp (split u) 2 ((law n P.prob).prod P.prob) := i.comp_measurePreserving r
  have b (z : ℕ) : |∫ x, -onSlot γ (shrink z) P (split u) x * split w x
      ∂(law n P.prob).prod P.prob| ≤ price M L * (√(normSq P.prob u) * √(normSq P.prob w)) := by
    obtain ⟨o,q⟩ := slot_schur s (u := split u) (ε := shrink z)
      ⟨shrink_pos z,shrink_le z⟩ (m.comp r.measurable) y
    have a := Frame.pairing_bound o.neg k
    simp only [Pi.neg_apply,neg_sq] at a
    refine a.trans ((mul_le_mul (Real.sqrt_le_sqrt q)
      (Real.sqrt_le_sqrt (mp_int r j.integrable_sq).le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [show (∫ x, split u x ^ 2 ∂(law n P.prob).prod P.prob) = normSq P.prob u from
      mp_int r i.integrable_sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (price_nn s),mul_assoc]
    rfl
  exact le_of_tendsto' (bounded_subnet b).abs b

theorem source_norm {b : Velocity → ℝ} (s : Good γ M L P b) (m : Measurable u)
    (i : MemLp u 2 (law (n+1) P.prob)) (j : MemLp w 2 (law (n+1) P.prob))
    (r : MemLp d 2 (law (n+1+2) P.prob)) (a : normSq P.prob u ≤ A^2)
    (c : normSq P.prob d ≤ A^2) :
    |source γ P b u w d| ≤
      control γ M L P b * ((2*(((n+1:ℕ):ℝ))+2)*|A|) * √(normSq P.prob w) := by
  let N := ((n+1 : ℕ) : ℝ)
  let D := control γ M L P b
  have z : 0 ≤ N := Nat.cast_nonneg _
  have p := price_nn s.density
  have t : rate P.prob (directedKernel γ P b) ≤ D := by
    unfold D control rate
    exact le_add_of_nonneg_left (by positivity)
  have y : 0 ≤ rate P.prob (directedKernel γ P b) := Real.sqrt_nonneg _
  have x := y.trans t
  have est (k : Fin (n+1)) :
      |single γ P b (u ∘ place (Fin.last n)) (w ∘ place k)| ≤ D * (|A| * √(normSq P.prob w)) := by
    have y' := i.comp_measurePreserving (place_mp P (Fin.last n))
    have z' := j.comp_measurePreserving (place_mp P k)
    have u' : normSq P.prob (u ∘ place (Fin.last n)) = normSq P.prob u :=
      mp_int (place_mp P _) i.integrable_sq
    have w' : normSq P.prob (w ∘ place k) = normSq P.prob w :=
      mp_int (place_mp P _) j.integrable_sq
    unfold single
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (bilinear_norm s.density (m.comp (place_mp P _).measurable) y' z')
        (same_pair_bound s.one y' z'))) (same_pair_bound s.two y' z')).trans ?_)
    rw [u',w',← add_mul,← add_mul]
    apply mul_le_mul (le_add_of_nonneg_right y) _ (by positivity) x
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt a).trans_eq (Real.sqrt_sq_eq_abs _))
      (Real.sqrt_nonneg _)
  have q := Finset.sum_le_sum (s := Finset.univ) (fun k _ => est k)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  have rd := higherLevel_bound s.interaction j (r.comp_measurePreserving (lastTwo_mp P (n+1)))
  rw [show normSq P.prob (d ∘ lastTwo (n+1)) = normSq P.prob d from
    mp_int (lastTwo_mp P _) r.integrable_sq,
    Real.sqrt_mul (show 0 ≤ normSq P.prob w from integral_nonneg fun _ => sq_nonneg _)] at rd
  have e : √((N+1)*(N+2)) ≤ N+2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have g := rd.trans (mul_le_mul t (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt c).trans_eq (Real.sqrt_sq_eq_abs _)) (Real.sqrt_nonneg _))
    (by positivity) x)
  unfold source
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans q)
    (mul_le_mul e g (abs_nonneg _) (by positivity))).trans_eq (by
      change N * (D * (|A| * √(normSq P.prob w))) + (N+2) * (D * (√(normSq P.prob w) * |A|)) =
        D * ((2*N+2)*|A|) * √(normSq P.prob w)
      ring)

end Physical

end KacLandau.Hierarchy.Exchange
end

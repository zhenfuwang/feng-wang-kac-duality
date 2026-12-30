import KacLandau.HierarchyPhysicalLinearPair

/-! # Linearity of the physical forcing in the test function

The exchange integral is the limit along one fixed ultrafilter of
regularized charge pairings. Schur's estimate keeps these pairings
bounded for arbitrary weighted L² tests. Consequently addition and
scaling commute with the limit, even for merely measurable fields.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness

variable {γ M L : ℝ} {P : PDF Velocity} {b : Velocity → ℝ}
    {n : ℕ} {u w y z : Config (n+1) → ℝ}

theorem charge_subnet (s : Slice γ M L P) (m : Measurable u)
    (i : MemLp u 2 (law (n+1) P.prob)) (j : MemLp w 2 (law (n+1) P.prob)) :
    Tendsto (fun l => ∫ x, -onSlot γ (shrink l) P (split u) x * split w x
      ∂(law n P.prob).prod P.prob) subnet (𝓝 (bilinear γ P u w)) := by
  let ν := (law n P.prob).prod P.prob
  have r := split_mp P n
  have a : MemLp (split u) 2 ν := i.comp_measurePreserving r
  have k : MemLp (split w) 2 ν := j.comp_measurePreserving r
  refine bounded_subnet (C := √(price M L ^ 2 * ∫ x, split u x ^ 2 ∂ν) *
    √(∫ x, split w x ^ 2 ∂ν)) (fun l => ?_)
  obtain ⟨o,q⟩ := slot_schur s (u := split u) (ε := shrink l)
    ⟨shrink_pos l,shrink_le l⟩ (m.comp r.measurable) a
  have e := Frame.pairing_bound o.neg k
  simp only [Pi.neg_apply,neg_sq] at e
  exact e.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt q) (Real.sqrt_nonneg _))

theorem bilinear_linear (s : Slice γ M L P) (m : Measurable u)
    (i : MemLp u 2 (law (n+1) P.prob)) (j : MemLp w 2 (law (n+1) P.prob))
    (k : MemLp y 2 (law (n+1) P.prob)) (c : ℝ)
    (e : z =ᵐ[law (n+1) P.prob] fun x => c * w x + y x) :
    bilinear γ P u z = c * bilinear γ P u w + bilinear γ P u y := by
  have a := ((charge_subnet s m i j).const_mul c).add (charge_subnet s m i k)
  unfold bilinear
  refine Tendsto.limUnder_eq (a.congr' (Eventually.of_forall fun l => ?_))
  have r := split_mp P n
  have p : MemLp (split u) 2 ((law n P.prob).prod P.prob) := i.comp_measurePreserving r
  have q : MemLp (split w) 2 ((law n P.prob).prod P.prob) := j.comp_measurePreserving r
  have v : MemLp (split y) 2 ((law n P.prob).prod P.prob) := k.comp_measurePreserving r
  have h := (slot_schur s (u := split u) (ε := shrink l)
    ⟨shrink_pos l,shrink_le l⟩ (m.comp r.measurable) p).1.neg
  refine (integral_linear_ae (h.integrable_mul q) (h.integrable_mul v) c ?_).symm
  have t : split z =ᵐ[(law n P.prob).prod P.prob] fun x => c * split w x + split y x :=
    r.quasiMeasurePreserving.ae e
  filter_upwards [t] with x hx
  simp only [hx,Pi.mul_apply,Pi.neg_apply]
  ring

theorem single_linear (s : Good γ M L P b) (m : Measurable u)
    (i : MemLp u 2 (law (n+1) P.prob)) (j : MemLp w 2 (law (n+1) P.prob))
    (k : MemLp y 2 (law (n+1) P.prob)) (c : ℝ)
    (e : z =ᵐ[law (n+1) P.prob] fun x => c * w x + y x) :
    single γ P b u z = c * single γ P b u w + single γ P b u y := by
  unfold single
  rw [bilinear_linear s.density m i j k c e,same_linear s.one i j k c e,
    same_linear s.two i j k c e]
  ring

theorem source_linear {n : ℕ} {u : Config (n+1) → ℝ}
    {d : Config (n+1+2) → ℝ} {b : Velocity → ℝ} (s : Good γ M L P b) (m : Measurable u)
    (i : MemLp u 2 (law (n+1) P.prob)) (r : MemLp d 2 (law (n+1+2) P.prob))
    {w y z : Config (n+1) → ℝ} (j : MemLp w 2 (law (n+1) P.prob))
    (k : MemLp y 2 (law (n+1) P.prob)) (c : ℝ)
    (e : z =ᵐ[law (n+1) P.prob] fun x => c * w x + y x) :
    source γ P b u z d = c * source γ P b u w d + source γ P b u y d := by
  have h (l : Fin (n+1)) :
      single γ P b (u ∘ place (Fin.last n)) (z ∘ place l) =
        c * single γ P b (u ∘ place (Fin.last n)) (w ∘ place l) +
          single γ P b (u ∘ place (Fin.last n)) (y ∘ place l) :=
    single_linear s (m.comp (place_mp P _).measurable) (i.comp_measurePreserving (place_mp P _))
      (j.comp_measurePreserving (place_mp P l)) (k.comp_measurePreserving (place_mp P l)) c
      ((place_mp P l).quasiMeasurePreserving.ae e)
  unfold source
  rw [higher_linear s.interaction (r.comp_measurePreserving (lastTwo_mp P _)) j k c e]
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end KacLandau.Hierarchy.Exchange.Physical
end

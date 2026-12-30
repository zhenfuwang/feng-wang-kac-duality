import KacLandau.HierarchyDirectRelabel

/-! # Splitting the weighted source at the energy test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}

theorem loss_eq (s : Good γ M L P b) (i : MemLp φ 2 (law (n+1) P.prob)) :
    loss γ P b φ φ = single γ P b φ φ - sameLevel P.prob (directedKernel γ P b) φ := by
  have j : samePair P.prob (rest γ P b) φ φ =
      samePair P.prob (first P b) φ φ - samePair P.prob (directedRatio γ P) φ φ -
        sameLevel P.prob (directedKernel γ P b) φ := by
    have x := (same_mixed s.one i i).1
    have y := (same_mixed s.two i i).1
    have z := (same_mixed s.interaction i i).1
    unfold sameRow at x y z
    simp only [samePair,sameLevel,rest,sub_mul]
    erw [integral_sub (f := fun t => sameRow P.prob (first P b) φ φ t -
      sameRow P.prob (directedRatio γ P) φ φ t) (x.sub y) z,integral_sub x y]
  rw [loss,j,single]
  ring

theorem loss_le (s : Good γ M L P b) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob)) :
    |loss γ P b φ φ| ≤ control γ M L P b * normSq P.prob φ := by
  rw [loss_eq s i,single]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  unfold control
  linarith only [bilinear_bound s.density m i i le_rfl,same_bound s.one i i le_rfl,
    same_bound s.two i i le_rfl,sameLevel_bound s.interaction i]

theorem exchange_bound (s : Good γ M L P b) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob)) :
    |exchange γ P b φ| ≤ ((n+1 : ℕ) : ℝ) * (control γ M L P b * normSq P.prob φ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have a (l : Fin (n+1)) := loss_le s (m.comp (place_mp P l).measurable)
    (i.comp_measurePreserving (place_mp P l))
  have z (l : Fin (n+1)) : normSq P.prob (φ ∘ place l) = normSq P.prob φ :=
    mp_int (place_mp P l) i.integrable_sq
  simp only [z] at a
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun l _ => a l)

theorem loss_relabel (s : Good γ M L P b) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob))
    (c : invariant P φ) (l q : Fin (n+1)) :
    loss γ P b (φ ∘ place l) (φ ∘ place q) = loss γ P b φ φ := by
  rw [loss,loss,charge_congr s.density (m.comp (place_mp P _).measurable) m
    (m.comp (place_mp P _).measurable) (i.comp_measurePreserving (place_mp P _))
    (i.comp_measurePreserving (place_mp P _)) (c.place_eq l) (c.place_eq q),
    same_congr (c.place_eq l) (c.place_eq q)]

theorem split_source {d : Config (n+1+2) → ℝ}
    (s : Good γ M L P b) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob))
    (c : invariant P φ) (e : invariant P d) :
    source γ P b φ φ d - exchange γ P b φ =
      ((n+1 : ℕ) : ℝ) * sameLevel P.prob (directedKernel γ P b) φ +
      √((((n+1 : ℕ) : ℝ)+1)*(((n+1 : ℕ) : ℝ)+2)) *
        higherLevel P.prob (directedKernel γ P b) φ d := by
  have r : higherLevel P.prob (directedKernel γ P b) φ (d ∘ lastTwo (n+1)) =
      higherLevel P.prob (directedKernel γ P b) φ d := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod ((mp_insert_two P.prob _).quasiMeasurePreserving.ae_eq_comp
      e.last_eq)] with z hz
    exact congrArg (_ * ·) (integral_congr_ae (hz.mono fun _ hx => congrArg (_ * ·) hx))
  have l (q : Fin (n+1)) : single γ P b (φ ∘ place (Fin.last n)) (φ ∘ place q) =
      single γ P b φ φ := by
    have a := c.place_eq (Fin.last n)
    have z := c.place_eq q
    rw [single,single,charge_congr s.density (m.comp (place_mp P _).measurable) m
      (m.comp (place_mp P _).measurable) (i.comp_measurePreserving (place_mp P _))
      (i.comp_measurePreserving (place_mp P _)) a z,same_congr a z,same_congr a z]
  simp only [source,exchange,r,l,loss_relabel s m i c,loss_eq s i,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

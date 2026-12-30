import KacLandau.HierarchyDirectContinuity

/-! # Relabelling the ordered interactions in the symmetric hierarchy -/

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

def invariant (P : PDF Velocity) (u : Config n → ℝ) :=
  ∀ ρ : Perm n, (u ∘ fun x => x ∘ ρ) =ᵐ[law n P.prob] u

def send (i j : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  i.insertNth j j.succAbove

theorem send_inverse (i j : Fin (n+1)) :
    Function.LeftInverse (send j i) (send i j) := by
  intro x
  cases x using Fin.succAboveCases i <;> simp [send]

theorem relocate (i : Fin (n+1)) : ∃ ρ : Perm (n+1),
    ∀ x : Config (n+1), place i x = x ∘ ρ := by
  refine ⟨⟨send i 0,send 0 i,send_inverse _ _,send_inverse _ _⟩,fun x => ?_⟩
  let z := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) 0) x
  have h : prependVelocity z.1 z.2 = x := (MeasurableEquiv.symm_apply_apply _ x)
  conv_lhs => rw [← h,place_insert]
  change _ = x ∘ send i 0
  change ((0 : Fin (n+1)).insertNth z.1 z.2 : Config (n+1)) = x at h
  rw [← h]
  funext j
  cases j using Fin.succAboveCases i <;> simp [send]

theorem invariant.place_eq (m : invariant P φ) (i : Fin (n+1)) :
    φ ∘ place i =ᵐ[law (n+1) P.prob] φ := by
  obtain ⟨ρ,e⟩ := relocate i
  simpa only [funext e] using m ρ

theorem invariant.last_eq {d : Config (n+2) → ℝ} (m : invariant P d) :
    d ∘ lastTwo n =ᵐ[law (n+2) P.prob] d := by
  have c := m.place_eq (Fin.last (n+1))
  exact ((place_mp P _).quasiMeasurePreserving.ae_eq_comp c).trans c

theorem same_congr {V : Velocity × Velocity → ℝ} {g h : Config (n+1) → ℝ}
    (i : φ =ᵐ[law (n+1) P.prob] g) (j : ψ =ᵐ[law (n+1) P.prob] h) :
    samePair P.prob V φ ψ = samePair P.prob V g h := by
  have a := Measure.ae_ae_of_ae_prod ((mp_insert P.prob n).quasiMeasurePreserving.ae_eq_comp i)
  have b := Measure.ae_ae_of_ae_prod ((mp_insert P.prob n).quasiMeasurePreserving.ae_eq_comp j)
  rw [samePair,samePair]
  refine integral_congr_ae ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae a,
    measurePreserving_snd.quasiMeasurePreserving.ae b] with z p q
  exact congrArg (V z * ·) (integral_congr_ae ((p.and q).mono fun _ h => congrArg₂ _ h.1 h.2))

theorem charge_congr {g h : Config (n+1) → ℝ}
    (s : Slice γ M L P) (a : Measurable φ) (d : Measurable g) (c : Measurable ψ)
    (j : MemLp φ 2 (law (n+1) P.prob)) (l : MemLp ψ 2 (law (n+1) P.prob))
    (x : φ =ᵐ[law (n+1) P.prob] g) (y : ψ =ᵐ[law (n+1) P.prob] h) :
    bilinear γ P φ ψ = bilinear γ P g h := by
  have r (U : Config (n+1) → ℝ) (V W : Config (n+1) → ℝ)
      (e : V =ᵐ[law (n+1) P.prob] W) : bilinear γ P U V = bilinear γ P U W := by
    unfold bilinear
    congr 1
    funext k
    exact integral_congr_ae (((split_mp P _).quasiMeasurePreserving.ae_eq_comp e).mono
      fun _ he => congrArg (_ * ·) he)
  rw [charge_swap s a j c l,r ψ _ _ x,charge_swap s c l d (j.ae_eq x),r g _ _ y]

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

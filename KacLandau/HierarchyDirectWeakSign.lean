import KacLandau.HierarchyDirectTransfer

/-! # The exchange estimate for the weak gradient obtained from the equation -/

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
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}

open Entropy.Root

theorem smoothed (h : MemLp φ 2 volume) :
    Strong volume (fun m => mollify m φ) φ :=
  ⟨fun m => (smooth_contraction m h).1,h,strong_sq h⟩

theorem weak_sign (p : Spatial γ P.val) (y : ∀ x, 0 < P x) (s : Good γ M L P b)
    (m : Measurable φ) (h : Integrable φ) (l : MemLp φ 2 volume)
    (d : ∀ i, Strong volume (fun j => gradients (mollify j φ) i) (D i))
    (g : 0 < δ) (k : ℕ) :
    0 ≤ (1+δ) * thermal γ P k φ D +
      (1+δ⁻¹) * radius k * expense (n+1) M L + exchange γ P b (test k φ) := by
  obtain ⟨σ,z,r⟩ := (smoothed l).subsequence
  have c (j) := (moll_two (σ j) h).continuous.measurable
  have a := thermal_limit (G := fun j => gradients (mollify (σ j) φ))
    p k m c r (fun i => (d i).along z)
  have w := exchange_limit s (fun j => test_m k (c j)) (test_m k m) (test_fixed P k m c r)
  exact ge_of_tendsto (((a.const_mul (1+δ)).add_const _).add w)
    (Eventually.of_forall fun j => smooth_sign p y s (moll_two _ h)
      (fun i => (d i).lp (σ j)) g k)

variable {U : ℝ → Config (n+1) → ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

theorem sections (h : Field T U) (d : Derivatives basisAt T U E) :
    ∀ᵐ t ∂times T, ∀ i, Strong volume (fun j => gradients (mollify j (U t)) i)
      (fun x => E i (t,x)) := by
  refine ae_all_iff.mpr fun i => ?_
  have r (j) := Measure.ae_ae_of_ae_prod ((d.weak i).commute h (d.lp i) (d.measurable i) j)
  filter_upwards [slices_l2 (d.lp i),ae_all_iff.mpr r] with t ht e
  exact (smoothed ht).congr e EventuallyEq.rfl

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

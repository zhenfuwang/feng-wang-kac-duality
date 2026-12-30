import KacLandau.HierarchyDirectSign
import KacLandau.HierarchyIdentifySequence

/-! # Uniqueness in the symmetric distributional hierarchy, including the mean -/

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
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}
open PhysicalProbe
variable {X K : ℝ → ℝ}

theorem unique (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ j, Rows.Joint (v j)) (b : Uniform f T v A) (sym : Identify.Symmetric f T v)
    (r : Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) 0) :
    ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  have z := positive_levels q h info mom tp m b sym
  intro n
  filter_upwards [Identify.profile_of_positive z h info mom tp m b r n] with t ht
  exact ht.trans (ae_of_all _ fun x => by simp [traceProfile])

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

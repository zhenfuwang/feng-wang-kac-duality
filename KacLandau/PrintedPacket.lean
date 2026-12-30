import KacLandau.HardScaleGaussian
import KacLandau.AppendixInitialMass

/-! # Scaled convolution bounds for a concentrated smooth density -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

/-- The variables are in units of the cutoff radius. The first term
carries the local score and the second corrects the physical energy. -/
structure Packet (ρ ε C : ℝ) (p q : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  corr : ContDiff ℝ ∞ q
  pos : ∀ x, 0 ≤ p x
  nonneg : ∀ x, 0 ≤ q x
  cap : ∀ x, p x ≤ C
  away : ∀ x, C < ‖x‖ → p x = 0
  small : ∀ x, q x ≤ C * ε^8
  flat : ∀ i x, |dx i q x| ≤ C * ε^8
  d1 : ∀ i x, ρ * |dx i p x| ≤ C * (p x + ε^4)
  d2 : ∀ i j x, ρ^2 * |dx i (dx j p) x| ≤ C * (p x + ε^4)
  d3 : ∀ i j k x, ρ^3 * |dx i (dx j (dx k p)) x| ≤ C * (p x + ε^4)
  d4 : ∀ i j k l x, ρ^4 * |dx i (dx j (dx k (dx l p))) x| ≤ C * (p x + ε^4)
  int : Integrable (fun x => p x + q x)
  mass : (∫ x, p x + q x) = 1

def prod (R : Velocity → ℝ) (x : Config 2) := R (x 0) * R (x 1)

end KacLandau.Appendix.Printed
end

import KacLandau.JointFullRates

/-! # A smooth bounded approximation of the power-law collision frequency -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def soft (γ ε s : ℝ) := ((ε ^ 2 * s ^ 2 + ε ^ 2) / (1 + ε ^ 4 * s ^ 2)) ^ (γ / 2)

end KacLandau.JointFisher.Angular.Full
end

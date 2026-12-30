import KacLandau.JointFisherSmooth

/-! # Joint Fisher information for the Landau master equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


/-!
The complete weak monotonicity theorem for Maxwell molecules is
`IntegratedWeak.jointFisher_antitone`. The simultaneous-translation
component for every exponent is `IntegratedWeak.shiftFisher_antitone`.
The stronger regularity result for the full gradient when |γ| ≤ 2 is
`JointFisher.Angular.ClassicalMaster.antitone`.

To pass from smooth trajectories to a given curve, lower semicontinuity
at the later time needs an upper approximation of the initial Fisher
information. No such approximation is required in the Maxwell theorem.
-/

namespace JointFisher.Angular

/-- Passage to endpoints for a sequence of classical master trajectories.
Only convergence of integrals of compactly supported continuous functions
at the later endpoint and an upper estimate at the earlier endpoint enter. -/
theorem limit_le {γ : ℝ} {s : ℝ} {G : ℕ → ℝ → PDF (Config n)}
    (lo : -2 ≤ γ) (hi : γ ≤ 2)
    (a : ∀ k, ClassicalMaster γ T (G k))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (e : s ≤ t)
    (h : ∀ g : Config n → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun k => ∫ x, g x ∂(G k t).prob) atTop (𝓝 (∫ x, g x ∂Q.prob)))
    (b : ∀ C, P.jointFisher < C → ∀ᶠ k in atTop, (G k s).jointFisher ≤ C) :
    Q.jointFisher ≤ P.jointFisher := by
  refine le_of_forall_gt_imp_ge_of_dense (fun C d =>
    PDF.jointFisher_le_of_tendsto (G := fun k => G k t) h ?_)
  filter_upwards [b C d] with k hk
  exact ((a k).antitone lo hi hs ht e).trans hk

end JointFisher.Angular

end KacLandau
end

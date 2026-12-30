import KacLandau.PrintedJumpProfile

/-! # Weak evolution of the unnormalized density in cutoff units -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

structure Evolution (b T : ℝ) (G : ℝ → Config 2 → ℝ) : Prop where
  nn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ G t x
  cont : ∀ t ∈ Icc 0 T, Continuous (G t)
  eqn : ∀ φ : Config 2 → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IntegrableOn (fun s => ∫ x, G s x * op b φ x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (∫ x, G t x * φ x) =
      (∫ x, G 0 x * φ x) + ∫ s in Ioc 0 t, ∫ x, G s x * op b φ x

end KacLandau.Appendix.Printed
end

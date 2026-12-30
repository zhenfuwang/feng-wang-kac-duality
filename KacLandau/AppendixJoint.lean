import KacLandau.JointFullArticle
import KacLandau.JointRecoveryRoot
import KacLandau.AppendixNextDissipation

/-! # Appendix A. Entropy and joint Fisher estimates on the same weak solution -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
open Barrier.Entropy MaxwellMolecules

variable {n : ℕ} {T γ : ℝ} {P : PDF (Config n)} {G : ℝ → PDF (Config n)}

/-- Finite initial information yields a weak square-root gradient in every
direction of configuration space at every time, including vacuum. -/
theorem IntegratedWeak.entropy_and_jointFisher
    (g : IntegratedWeak (landauMaster γ n) T P G) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < T) (i : Integrable energy P.prob) (e : Exchangeable P.prob) :
    AntitoneOn (fun t => (G t).entropy + dissipation γ G t) (Icc 0 T) ∧
    AntitoneOn (fun t => (G t).jointFisher) (Icc 0 T) ∧
    (P.jointFisher ≠ ⊤ → ∀ t ∈ Icc 0 T,
      ∃ D : Config n → JointFisher.Vec n, MemLp D 2 volume ∧
        (G t).jointFisher = ENNReal.ofReal (4 * ∫ x, ‖D x‖^2) ∧
        ∀ (i : Index n) (ψ : Config n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          (∫ x, √(G t x) * fderiv ℝ ψ x (unit i)) = -∫ x, D x i * ψ x) := by
  refine ⟨g.entropy_with_dissipation lo hi i p, g.jointFisher_antitone_exchangeable lo hi e,
    fun f _ ht => JointFisher.Recovery.weak_root ?_⟩
  exact ((g.jointFisher_le_exchangeable lo hi e ht).trans_lt (lt_top_iff_ne_top.mpr f)).ne

end KacLandau
end

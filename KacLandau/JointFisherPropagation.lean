import KacLandau.JointFisherDistribution
import KacLandau.Initial

/-! # Propagation of the full distributional score estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


theorem IntegratedWeak.jointScore_bound
    (a : IntegratedWeak (landauMaster 0 n) T P F) (b : P.jointFisher ≠ ⊤)
    (ht : t ∈ Icc 0 T) :
    ∃ w : JointFisher.Scores (F t), JointFisher.WeakScore (F t) w ∧
      (∫ x, ‖w x‖^2 ∂(F t).prob) ≤ P.jointFisher.toReal := by
  have h := a.jointFisher_le_initial ht
  obtain ⟨w,d⟩ := JointFisher.finite_iff.mp (ne_top_of_le_ne_top b h)
  exact ⟨w,d,(ENNReal.ofReal_le_iff_le_toReal b).mp (d.eq_integral.symm.le.trans h)⟩

end KacLandau
end

import KacLandau.PrintedFlow
import KacLandau.PrintedEvolution

/-! # Scaled equation with the physical hard cutoff -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier

def resCut (b r : ℝ) := step b ((b^6)^2*r)

abbrev Scaled (b : ℝ) (G : Path) := Flow (-3) ((b^6)^2) (resCut b) G

variable {b : ℝ}

theorem resCut_eq (h : 0 < b) :
    regularized (-3) ((b^6)^2) (resCut b) 2 = op b := by
  funext φ x
  have e (s : ℝ) : resCut b (s / (b^6)^2) = step b s := by
    rw [resCut,mul_div_cancel₀ _ (by positivity)]
  simp only [op,regularized,e,div_one,one_mul,add_sub_cancel_right]

theorem resCut_smooth (b : ℝ) : ContDiff ℝ ∞ (resCut b) :=
  (step_smooth b).comp (show ContDiff ℝ ∞ (fun r => (b^6)^2*r) by fun_prop)

theorem resCut_zero (h : b ∈ Ioc (0:ℝ) 1) (r : ℝ) (l : r ≤ 1) : resCut b r = 0 :=
  step_zero b _ ((mul_le_of_le_one_right (sq_nonneg _) l).trans
    (pow_le_one₀ (pow_nonneg h.1.le 6) (pow_le_one₀ h.1.le h.2)))

def resCut_profile (h : b ∈ Ioc (0:ℝ) 1) : ViscousWalk.Profile (resCut b) :=
  ⟨1,le_rfl,(resCut_smooth b).continuous.measurable,fun _ => step_unit h _⟩

end KacLandau.Appendix.Printed
end

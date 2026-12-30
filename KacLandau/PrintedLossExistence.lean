import KacLandau.PrintedLossBasic

/-! # Classical evolution in the coordinates of the cutoff -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Parabolic

theorem scaled_exists {b : ℝ} (h : b ∈ Ioc (0:ℝ) 1) {R : Velocity → ℝ}
    (d : ContDiff ℝ ∞ R) (i : Integrable R) (u : ∀ x, 0 < R x)
    {M : ℝ} (m : 0 < M) (l : ∀ x, R x ≤ M) :
    ∃ G, Scaled b G ∧ G 0 = prod R ∧ (∀ t x, G t x ≤ M^2) ∧ ∀ T > 0, Evolution b T G := by
  have p := pow_pos (pow_pos h.1 6) 2
  have n (x : Plane) : 0 < prod R x := mul_pos (u _) (u _)
  have a : 0 < ∫ x, prod R x :=
    integral_pos_of_integrable_nonneg_nonzero (prod_smooth d).continuous
      (prod_integral i).1 (fun _ => (n _).le) (n 0).ne'
  have z (x : Plane) : prod R x ≤ M^2 := by
    rw [prod,sq]
    exact mul_le_mul (l _) (l _) (u _).le m.le
  obtain ⟨G,e,j,k⟩ := exists_flow (γ := -3) le_rfl (by norm_num) p (resCut_profile h)
    (resCut_smooth b) (resCut_zero h) (prod_smooth d) (fun _ => (n _).le) (prod_integral i).1 a
    (pow_pos m 2) z
  refine ⟨G,e,j,k,fun T t => ⟨fun _ _ => e.nn _,fun _ r => (e.smooth _ r.1).continuous,?_⟩⟩
  rw [← resCut_eq h.1]
  exact e.eqn T t

theorem op_int {b : ℝ} (h : b ∈ Ioc (0:ℝ) 1) {φ : Plane → ℝ}
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) : Integrable (op b φ) := by
  rw [← resCut_eq h.1]
  have w := ViscousWalk.consistent_profile (-3) (pow_pos (pow_pos h.1 6) 2) (resCut_profile h)
    2 le_rfl (by norm_num)
  exact (w φ d k).int'

end KacLandau.Appendix.Printed
end

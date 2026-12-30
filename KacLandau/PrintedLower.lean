import KacLandau.PrintedLowerTest

/-! # Divergence of the unnormalized joint Fisher information in Appendix A -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open JointFisher MaxwellMolecules

open Metric

private theorem initial_c1 {χ : ℝ → ℝ} (d : ContDiff ℝ 1 χ)
    (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0)
    {ε : ℝ} (p : 0 < ε) {P : PDF Velocity} (a : ContDiff ℝ 1 P.val) :
    ContDiff ℝ 1 (prod (printedInitial χ P.val ε)) := by
  have c : ContDiff ℝ 1 (fun v : Velocity => χ (ε * ‖v‖)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases e : v = 0
    · subst v
      have t : Continuous (fun v : Velocity => ε * ‖v‖) := by fun_prop
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [t.continuousAt.eventually (gt_mem_nhds
        (show ε * ‖(0:Velocity)‖ < 1 by simp))] with x hx
      exact cut _ ⟨by positivity,hx.le⟩
    exact d.contDiffAt.comp v (contDiffAt_const.mul (contDiffAt_id.norm ℝ e))
  have b : ContDiff ℝ 1 (printedInitial χ P.val ε) :=
    (a.add contDiff_const).mul
      ((contDiff_const.sub c).add (c.mul (contDiff_id.norm_sq ℝ).neg.exp))
  have k (i : Fin 2) : ContDiff ℝ 1 (fun x : Config 2 => printedInitial χ P.val ε (x i)) :=
    b.comp (show ContDiff ℝ 1 (fun x : Config 2 => x i) by fun_prop)
  exact (k 0).mul (k 1)

/-- No estimate on the derivatives, size or concentration of the mollifications
is required. The additive background already forces divergence at time zero. -/
theorem lower {χ : ℝ → ℝ} (d : ContDiff ℝ 1 χ)
    (cut : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (bound : ∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1)
    (far : ∀ r, 2 ≤ r → χ r = 1) (g : ℝ → PDF Velocity)
    (a : ∀ ε, 0 < ε → ContDiff ℝ 1 (g ε).val) :
    Tendsto (fun ε => rawFisher (prod (printedInitial χ (g ε).val ε))) (𝓝[>] 0) (𝓝 ⊤) := by
  have y := printed_mass_obstruction d.continuous cut bound far
    (g := fun ε => (g ε).val) (fun ε _ => (g ε).nonneg) (fun ε _ => (g ε).int)
  have l := ENNReal.tendsto_ofReal_atTop.comp (y.const_mul_atTop ball_positive)
  refine tendsto_nhds_top_mono l ?_
  filter_upwards [self_mem_nhdsWithin,test_lower d.continuous cut bound far] with ε he h
  have p : 0 < ε := he
  have i := printed_integrable d.continuous bound far (g ε).int p
  have n := printed_nn_aux bound p (g ε)
  have m := printed_mass_lower cut bound (g ε).nonneg p i
  refine (ENNReal.ofReal_le_ofReal (h (g ε))).trans
    (test_le_rawFisher (initial_c1 d cut p (a ε p)) (raw_prod_int i)
      (fun x => mul_nonneg (n _) (n _)) ?_ (test ε))
  rw [raw_prod_mass]
  exact pow_pos (lt_of_lt_of_le (mul_pos ball_positive (pow_pos (inv_pos.mpr p) 2)) m) 2

end KacLandau.Appendix.Printed
end

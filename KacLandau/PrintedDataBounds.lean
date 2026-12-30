import KacLandau.PrintedDataMollifier

/-! # Smoothness and Gaussian bounds of the printed initial density -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KacLandau.Appendix.Printed
open Barrier

variable {ε : ℝ} {χ : ℝ → ℝ}

theorem radial_smooth (d : ContDiff ℝ ∞ χ) (z : ∀ r ≤ 1, χ r = 0) (ε : ℝ) :
    ContDiff ℝ ∞ (fun v : Velocity => χ (ε * ‖v‖)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases e : v = 0
  · subst v
    have c : Continuous (fun v : Velocity => ε * ‖v‖) := by fun_prop
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds
      (show ε * ‖(0:Velocity)‖ < 1 by simp))] with x hx
    exact z _ hx.le
  exact d.contDiffAt.comp v (contDiffAt_const.mul (contDiffAt_id.norm ℝ e))

theorem smooth_initial (d : ContDiff ℝ ∞ χ) (z : ∀ r ≤ 1, χ r = 0)
    (P : PDF Velocity) (p : 0 < ε) :
    ContDiff ℝ ∞ (printedInitial χ (mollify P p).val ε) := by
  have c := radial_smooth d z ε
  exact ((mollify_smooth P p).add contDiff_const).mul
    ((contDiff_const.sub c).add (c.mul (contDiff_id.norm_sq ℝ).neg.exp))

theorem integrable_initial (c : Truncation χ) (d : Continuous χ)
    (P : PDF Velocity) (p : 0 < ε) : Integrable (printedInitial χ (mollify P p).val ε) :=
  printed_integrable d (fun r _ => c.unit r) c.far (mollify P p).int p

theorem blend (c : Truncation χ) (a s : ℝ) (b : s ≤ 1) :
    s ≤ 1 - χ a + χ a * s ∧ 1 - χ a + χ a * s ≤ 1 := by
  obtain ⟨u,l⟩ := c.unit a
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr b)]
  linarith [mul_le_of_le_one_right u b]

theorem lower_initial (c : Truncation χ) (P : PDF Velocity) (p : 0 < ε) (v : Velocity) :
    ε * Real.exp (-(‖v‖^2)) ≤ printedInitial χ (mollify P p).val ε v :=
  mul_le_mul (le_add_of_nonneg_left ((mollify P p).nonneg v))
    (blend c _ _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).1
    (Real.exp_pos _).le (add_nonneg ((mollify P p).nonneg v) p.le)

theorem upper_initial (c : Truncation χ) (P : PDF Velocity) (p : 0 < ε) :
    ∃ C > 0, ∀ v, printedInitial χ (mollify P p).val ε v ≤ C * Real.exp (-(‖v‖^2)) := by
  obtain ⟨M,m,b⟩ := mollify_bounded P p
  let R := (2/ε)^2
  refine ⟨(M+ε) * Real.exp R,by positivity,fun v => ?_⟩
  rw [printedInitial,mul_assoc,← Real.exp_add]
  have w := Real.exp_pos (-(‖v‖^2))
  have r := blend c (ε * ‖v‖) _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖v‖)))
  refine mul_le_mul (add_le_add_left (b v) _) ?_ (w.le.trans r.1) (by positivity)
  by_cases h : 2 ≤ ε * ‖v‖
  · rw [c.far _ h,sub_self,zero_add,one_mul]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (sq_nonneg _))
  have a : ‖v‖ ≤ 2 / ε := (le_div_iff₀ p).mpr (by rw [mul_comm]; exact (not_le.mp h).le)
  refine r.2.trans (Real.one_le_exp_iff.mpr ?_)
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) a 2)

end KacLandau.Appendix.Printed
end

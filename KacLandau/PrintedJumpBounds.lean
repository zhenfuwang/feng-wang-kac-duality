import KacLandau.PrintedJumpProfile

/-! # Each cutoff has bounded derivatives at all orders -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard

theorem step_bounded {b : ℝ} (h : b ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    ∃ C : ℝ, ∀ r, |iteratedDeriv n (step b) r| ≤ C := by
  have k : HasCompactSupport (deriv (step b)) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2))
    intro r hr
    rcases lt_or_ge r 1 with a|a
    · have e : step b =ᶠ[𝓝 r] fun _ => 0 :=
        (gt_mem_nhds a).mono fun t ht => step_zero b t (le_of_lt ht)
      rw [e.deriv_eq,deriv_const]
    have l : 2 < r := lt_of_not_ge fun u => hr ⟨a,u⟩
    have e : step b =ᶠ[𝓝 r] fun _ => 1 :=
      (lt_mem_nhds l).mono fun t ht => step_far h t (le_of_lt ht)
    rw [e.deriv_eq,deriv_const]
  have l (j : ℕ) : HasCompactSupport (iteratedDeriv j (deriv (step b))) := by
    induction j with
    | zero => rwa [iteratedDeriv_zero]
    | succ j u => rw [iteratedDeriv_succ]; exact u.deriv
  cases n with
  | zero =>
    refine ⟨1,fun r => ?_⟩
    rw [iteratedDeriv_zero,abs_of_nonneg (step_unit h r).1]
    exact (step_unit h r).2
  | succ j =>
    rw [iteratedDeriv_succ']
    have d : ContDiff ℝ ∞ (deriv (step b)) :=
      ((contDiff_succ_iff_deriv (n := ∞)).mp (by simpa using step_smooth b)).2.2
    exact (l j).exists_bound_of_continuous (d.continuous_iteratedDeriv j (by simp))

end KacLandau.Appendix.Printed
end

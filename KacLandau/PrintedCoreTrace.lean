import KacLandau.PrintedCoreSeed
import KacLandau.HardInitialBlock
import KacLandau.PrintedJumpCosts

/-! # A positive inner trace after mollifying the three packets -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

open Hard

variable {P η : PDF Velocity} {C : ℝ}

def cutoff : ℝ → ℝ := shellBump 1

theorem cutoff_diff : ContDiff ℝ ∞ cutoff := (shellBump 1).contDiff

theorem cutoff_supp : HasCompactSupport cutoff := (shellBump 1).hasCompactSupport

theorem cutoff_unit (r : ℝ) : cutoff r ∈ Icc 0 1 :=
  ⟨(shellBump 1).nonneg,(shellBump 1).le_one⟩

theorem cont_prod {f : Velocity → ℝ} (d : Continuous f) : Continuous (prod f) :=
  by unfold prod; fun_prop

private theorem sign (k : Kernel η C) (d : Seed P) (x : Config 2)
    (h : 1/2 ≤ s x) : 0 ≤ prod (conv P η).val x * A x := by
  by_cases p : conv P η (x 0) = 0
  · simp [prod,p]
  by_cases q : conv P η (x 1) = 0
  · simp [prod,q]
  have b (i : Axis) (e : i ≠ 0) : (z x i)^2 ≤ 1/16 := by
    have r := (abs_sub _ _).trans (add_le_add
      ((conv_size k d p).2 i e) ((conv_size k d q).2 i e))
    change |z x i| ≤ _ at r
    nlinarith [sq_abs (z x i),abs_nonneg (z x i)]
  have r : s x = (z x 0)^2 + (z x 1)^2 + (z x 2)^2 := by
    simp [s,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs]
  refine mul_nonneg (mul_nonneg ((conv P η).nonneg _) ((conv P η).nonneg _)) ?_
  unfold A
  linarith [b 1 (by decide),b 2 (by decide)]

theorem trace (k : Kernel η C) (d : Seed P) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), c ≤ ∫ x, prod (conv P η).val x * inside cutoff h x := by
  let x : Config 2 := ![basis 0,0]
  let W (y : Config 2) := (prod (conv P η).val y * A y) * cutoff (energy y)
  have b : s x = 1 := by simp [s,z,x]
  have a : A x = 1 := by simp [A,z,x]
  have y : energy x = 1 := by simp [energy,total,kinetic,x,Fin.sum_univ_two]
  have g : cutoff (energy x) = 1 := (shellBump 1).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,y]
    norm_num [shellBump])
  have j : 0 < W x := by
    unfold W
    rw [a,g,mul_one,mul_one]
    exact mul_pos (conv_pos k d d.side) (conv_pos k d d.center)
  have r : Continuous W :=
    ((cont_prod (conv_smooth k P).continuous).mul A_smooth.continuous).mul
      (cutoff_diff.continuous.comp energy_cont)
  have l : HasCompactSupport W := (energy_compact cutoff_supp).mul_left
  have w (v : Config 2) (e : 1/2 ≤ s v) : 0 ≤ W v :=
    mul_nonneg (sign k d v e) (cutoff_unit _).1
  obtain ⟨c,u,t⟩ := inner_trace r l w b j
  refine ⟨c,u,?_⟩
  filter_upwards [t] with h z
  refine z.trans_eq (integral_congr_ae (ae_of_all _ fun v => ?_))
  unfold W inside quad
  ring

end KacLandau.Appendix.Printed.Core
end

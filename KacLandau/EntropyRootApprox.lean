import KacLandau.EntropyRootMollifier

/-! # Simultaneous strong approximation of densities and weak angular derivatives -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {f g : Config n → ℝ} (m : ℕ)

theorem bound (i : Integrable f) (j : Integrable g) :
    lOne (mollify m f - mollify m g) ≤ lOne (f-g) := by
  have h := (i.sub j).abs
  unfold lOne
  rw [← mass m h]
  apply integral_mono ((int m i).sub (int m j)).abs (int m h)
  intro x
  simp only [Pi.sub_apply,mollify,convolution_mul]
  erw [← integral_sub ((kernel_compact m).convolutionExists_right (mul ℝ ℝ)
    i.locallyIntegrable (kernel_smooth m).continuous x)
    ((kernel_compact m).convolutionExists_right (mul ℝ ℝ)
    j.locallyIntegrable (kernel_smooth m).continuous x)]
  apply abs_integral_le_integral_abs.trans_eq
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [mul_apply',← sub_mul,abs_mul,abs_of_nonneg (kernel_nn m _)]

theorem contract (i : Integrable f) : lOne (mollify m f) ≤ lOne f := by
  simpa only [mollify,zero_convolution,sub_zero] using
    bound m i (integrable_zero _ _ _)

theorem strong_cont (d : Continuous f) (i : Integrable f) :
    Tendsto (fun j => lOne (mollify j f - f)) atTop (𝓝 0) := by
  have a := tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun j => (((int j i).sub i).abs.sub (int j i).abs).1) i.abs
    (fun j => ae_of_all _ fun x => show ‖|mollify j f x - f x| - |mollify j f x|‖ ≤ |f x| by
      simpa only [norm_eq_abs,sub_sub_cancel_left,abs_neg] using
        abs_abs_sub_abs_le_abs_sub (mollify j f x - f x) (mollify j f x))
    (f := fun x => -|f x|) (ae_of_all _ fun x => by
      simpa only [Pi.sub_apply,sub_self,abs_zero,zero_sub] using
        (((pt d x).sub_const (f x)).abs.sub (pt d x).abs))
  rw [integral_neg] at a
  have t := a.add_const (lOne f)
  rw [show -(∫ x, |f x|) + lOne f = 0 from neg_add_cancel _] at t
  refine squeeze_zero (fun _ => lOne_nn _) (fun j => ?_) t
  rw [integral_sub' ((int j i).sub i).abs (int j i).abs]
  change lOne (mollify j f - f) ≤ lOne (mollify j f - f) - lOne (mollify j f) + lOne f
  linarith [contract j i]

theorem strong (i : Integrable f) :
    Tendsto (fun j => lOne (mollify j f - f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨u,k,d,a⟩ := lOne_approx i (show 0 < ε/4 by positivity)
  have j : Integrable u := d.continuous.integrable_of_hasCompactSupport k
  filter_upwards [(strong_cont d.continuous j).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
    with r hr
  rw [dist_zero_right,Real.norm_of_nonneg (lOne_nn _)]
  have b := bound r i j
  have x := ((int r i).sub (int r j)).abs
  have y := ((int r j).sub j).abs
  have z := (i.sub j).abs
  refine lt_of_le_of_lt (integral_mono (((int r i).sub i).abs) ((x.add y).add z) (fun v => ?_)) ?_
  · simpa only [Real.dist_eq,Pi.add_apply,Pi.sub_apply,abs_sub_comm (u v) (f v)] using
      dist_triangle4 (mollify r f v) (mollify r u v) (u v) (f v)
  rw [integral_add' (x.add y) z,integral_add' x y]
  change lOne (mollify r f - mollify r u) + lOne (mollify r u - u) + lOne (f-u) < ε
  linarith

end KacLandau.Barrier.Entropy.Root
end

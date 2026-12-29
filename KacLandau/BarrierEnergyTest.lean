import KacLandau.BarrierAppendix

/-! # The regularized generator on the truncated quadratic energy -/

noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace KacLandau.Barrier
variable {n : ℕ}

theorem energy_laplacian (x : Config n) : laplacian energy x = 6 * n := by
  have d : ContDiff ℝ 2 (energy : Config n → ℝ) := energy_smooth.of_le (by norm_cast)
  have e (i : Fin n) (a : Axis) :
      fderiv ℝ (fderiv ℝ energy) x (Pi.single i (basis a)) (Pi.single i (basis a)) = 2 := by
    refine tendsto_nhds_unique (along_line d x (Pi.single i (basis a)))
      (tendsto_const_nhds.congr (fun j => ?_))
    simp only [centered,shift_energy]
    have z := radius_pos j
    field_simp
    ring
  simp [laplacian,e,Axis]
  ring

def profile (x : Config n) := shellCut 0 x * energy x

theorem profile_smooth : ContDiff ℝ 2 (profile : Config n → ℝ) :=
  (shellCut_smooth 0).mul (energy_smooth.of_le (by norm_cast))

theorem profile_compact : HasCompactSupport (profile : Config n → ℝ) :=
  (shellCut_support 0).mul_right

theorem profile_value : laplacian profile (0 : Config n) = 6 * n := by
  have e : profile =ᶠ[𝓝 (0 : Config n)] energy := by
    have z : energy (0 : Config n) < 1 := by simp [energy,total,kinetic]
    filter_upwards [energy_cont.continuousAt.eventually (gt_mem_nhds z)] with x hx
    have k : shellCut 0 x = 1 := by
      apply (shellBump 0).one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
      simpa [shellBump] using (le_of_lt hx)
    rw [profile,k,one_mul]
  rw [← energy_laplacian (0 : Config n)]
  simp only [laplacian,((e.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))]

theorem laplacian_mul {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (b : ℝ) (x : Config n) :
    laplacian (fun y => b * φ y) x = b * laplacian φ x := by
  have e : fderiv ℝ (fun y => b * φ y) = fun y => b • fderiv ℝ φ y :=
    funext fun y => fderiv_const_mul (d.differentiable (by decide) y) b
  have f := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  simp only [laplacian,e,fderiv_fun_const_smul f,_root_.smul_apply,smul_eq_mul,mul_sum]

def energyTest (m : ℕ) (x : Config n) := cutoff m x * energy x

theorem energyTest_smooth (m : ℕ) : ContDiff ℝ 2 (energyTest m : Config n → ℝ) :=
  (cutoff_smooth m).mul (energy_smooth.of_le (by norm_cast))

theorem energyTest_compact (m : ℕ) : HasCompactSupport (energyTest m : Config n → ℝ) :=
  (cutoff_compact m).mul_right

theorem energyTest_generator (γ ε : ℝ) (χ : ℝ → ℝ) (m : ℕ) (x : Config n) :
    regularized γ ε χ n (energyTest m) x = ε * laplacian profile (radius m • x) := by
  have k (l : Label n) : orbit l (energyTest m) x = fun _ => energyTest m x := by
    funext s
    simp only [orbit,energyTest,cutoff_hit,scale_hit_energy]
  rw [regularized_angular _ _ _ (energyTest_smooth m)]
  simp only [angular,k,deriv_const',mul_zero,zero_div,sum_const_zero,zero_add]
  have e : (fun y : Config n => profile (radius m • y)) =
      fun y => radius m ^ 2 * energyTest m y := by
    funext y
    have r : energy (radius m • y) = radius m ^ 2 * energy y := by
      simp [energy,total,kinetic,Pi.smul_apply,norm_smul,mul_pow,mul_sum]
    rw [profile,r,energyTest,cutoff,mul_left_comm]
  have p := laplacian_rescale profile_smooth (radius m) x
  rw [e,laplacian_mul (energyTest_smooth m)] at p
  rw [mul_left_cancel₀ (pow_pos (radius_pos m) 2).ne' p]

end KacLandau.Barrier
end

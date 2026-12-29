import KacLandau.EntropyWeak
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Angularly invariant approximate identities on configuration space

The norm on the configuration space is a supremum norm. A bump in the
total kinetic energy, in contrast, is exactly invariant under every
binary collision. We normalize this bump with respect to volume.
-/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {f g : Config n → ℝ} (m : ℕ)

def ballBump (m : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨radius m ^ 2 / 2, radius m ^ 2, by have := radius_pos m; positivity,
    half_lt_self (sq_pos_of_pos (radius_pos m))⟩

def raw (m : ℕ) (x : Config n) := ballBump m (energy x)

theorem raw_smooth : ContDiff ℝ 1 (raw m : Config n → ℝ) :=
  ((ballBump m).contDiff.comp energy_smooth).of_le (by norm_cast)

theorem raw_small {x : Config n} (hx : raw m x ≠ 0) : ‖x‖ < radius m := by
  by_contra! h
  refine hx ((ballBump m).zero_of_le_dist ?_)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact (pow_le_pow_left₀ (radius_pos m).le h 2).trans (norm_sq_le_energy _)

theorem raw_compact : HasCompactSupport (raw m : Config n → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (radius m)) fun _ hx =>
    by_contra fun h => hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact (raw_small m h).le)

theorem raw_int : Integrable (raw m : Config n → ℝ) :=
  (raw_smooth m).continuous.integrable_of_hasCompactSupport (raw_compact m)

theorem raw_pos : 0 < ∫ x : Config n, raw m x := by
  have e : raw m (0 : Config n) = 1 := by
    simp [raw,energy,KacLandau.total,kinetic]
    exact (ballBump m).one_of_mem_closedBall (Metric.mem_closedBall_self (ballBump m).rIn_pos.le)
  exact (raw_smooth m).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (raw_compact m) (fun _ => (ballBump m).nonneg) (e.trans_ne one_ne_zero)

def kernel (m : ℕ) (x : Config n) := raw m x / (∫ z : Config n, raw m z)

theorem kernel_smooth : ContDiff ℝ 1 (kernel m : Config n → ℝ) :=
  (raw_smooth m).div_const _

theorem kernel_nn (x : Config n) : 0 ≤ kernel m x :=
  div_nonneg (ballBump m).nonneg (raw_pos m).le

theorem kernel_int : Integrable (kernel m : Config n → ℝ) :=
  (raw_int m).div_const _

theorem kernel_one : (∫ x : Config n, kernel m x) = 1 := by
  unfold kernel
  rw [integral_div,div_self (raw_pos m).ne']

theorem kernel_compact : HasCompactSupport (kernel m : Config n → ℝ) :=
  HasCompactSupport.intro (raw_compact m).isCompact fun x h =>
    by simp [kernel,image_eq_zero_of_notMem_tsupport h]

theorem kernel_small :
    Tendsto (fun m => Function.support (kernel m : Config n → ℝ)) atTop (𝓝 0).smallSets := by
  rw [tendsto_smallSets_iff]
  intro s hs
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [radius_lim.eventually (gt_mem_nhds hr)] with j hj
  intro x hx
  apply e
  rw [Metric.mem_ball,dist_zero_right]
  exact (raw_small j (fun h => hx (by simp [kernel,h]))).trans hj

def mollify (m : ℕ) (f : Config n → ℝ) := f ⋆[mul ℝ ℝ] kernel m

theorem smooth (i : Integrable f) : ContDiff ℝ 1 (mollify m f) :=
  (kernel_compact m).contDiff_convolution_right (mul ℝ ℝ) i.locallyIntegrable (kernel_smooth m)

theorem int (i : Integrable f) : Integrable (mollify m f) :=
  i.integrable_convolution (mul ℝ ℝ) (kernel_int m)

theorem mass (i : Integrable f) : (∫ x, mollify m f x) = ∫ x, f x := by
  unfold mollify
  rw [integral_convolution _ i (kernel_int m),kernel_one,mul_apply',mul_one]

theorem nn (a : ∀ x, 0 ≤ f x) (x) : 0 ≤ mollify m f x :=
  integral_nonneg fun y => mul_nonneg (a y) (kernel_nn m _)

theorem pt (d : Continuous f) (x) :
    Tendsto (fun j => mollify j f x) atTop (𝓝 (f x)) := by
  have h := convolution_tendsto_right (μ := volume) (k := fun _ => x) (g := fun _ => f)
    (Eventually.of_forall (fun j => kernel_nn j)) (Eventually.of_forall kernel_one)
    kernel_small (Eventually.of_forall (fun _ => d.aestronglyMeasurable))
    ((d.tendsto x).comp tendsto_snd) tendsto_const_nhds
  refine h.congr (fun j => ?_)
  have : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
    (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
    (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩
  rw [convolution_lsmul_swap (μ := (volume : Measure (Config n)))]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

end KacLandau.Barrier.Entropy.Root
end

import KacLandau.BarrierComparison
import KacLandau.ShellCut
import KacLandau.Differentials

/-!
# Appendix A. Conservation of mass for the regularized equation

Test the equation with a fixed compact energy cutoff evaluated at x/(m+1).
Its angular contribution vanishes identically and its Laplacian decays
uniformly as (m+1)⁻². No uniform in time mass estimate is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → Config n → ℝ}

theorem laplacian_cont {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) :
    Continuous (laplacian φ) := by
  have h := (d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (h.clm_apply continuous_const).clm_apply continuous_const

theorem laplacian_compact {φ : Config n → ℝ} (k : HasCompactSupport φ) :
    HasCompactSupport (laplacian φ) := by
  let g (A : Config n →L[ℝ] Config n →L[ℝ] ℝ) :=
    ∑ i, ∑ a, A (Pi.single i (basis a)) (Pi.single i (basis a))
  exact ((k.fderiv ℝ).fderiv ℝ).comp_left (g := g) (by simp [g])

theorem laplacian_rescale {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) (r : ℝ)
    (x : Config n) :
    laplacian (fun y => φ (r • y)) x = r ^ 2 * laplacian φ (r • x) := by
  let L := r • ContinuousLinearMap.id ℝ (Config n)
  have e (u : Config n) := dd_comp u u x L (p := fun y => r • y)
    (fun _ => L.hasFDerivAt) (by fun_prop) d
  simp only [dd,L,_root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul,← mul_assoc,← sq] at e
  simp only [laplacian,e,mul_sum]

def cutoff (m : ℕ) (x : Config n) := shellCut 0 (radius m • x)

theorem cutoff_smooth (m : ℕ) : ContDiff ℝ 2 (cutoff m : Config n → ℝ) :=
  (shellCut_smooth 0).comp (show ContDiff ℝ 2 (fun x : Config n => radius m • x) by fun_prop)

theorem cutoff_compact (m : ℕ) : HasCompactSupport (cutoff m : Config n → ℝ) :=
  (shellCut_support 0).comp_smul (radius_pos m).ne'

theorem cutoff_hit (m : ℕ) (l : Label n) (x : Config n) (s : ℝ) :
    cutoff m (hit l s x) = cutoff m x := by
  have k (y : Config n) : energy (radius m • y) = radius m ^ 2 * energy y := by
    simp [energy,total,kinetic,Pi.smul_apply,norm_smul,mul_pow,mul_sum]
  simp only [cutoff,shellCut,k,scale_hit_energy]

theorem regularized_cutoff (γ ε : ℝ) (χ : ℝ → ℝ) (m : ℕ) (x : Config n) :
    regularized γ ε χ n (cutoff m) x =
      ε * (radius m ^ 2 * laplacian (shellCut 0) (radius m • x)) := by
  have k (l : Label n) : orbit l (cutoff m) x = fun _ => cutoff m x :=
    funext (cutoff_hit m l x)
  rw [regularized_angular _ _ _ (cutoff_smooth m)]
  simp only [angular,k,deriv_const',mul_zero,zero_div,sum_const_zero,zero_add]
  exact congrArg (ε * ·) (laplacian_rescale (shellCut_smooth 0) _ _)

theorem mass_cutoff {u : Config n → ℝ} (i : Integrable u) :
    Tendsto (fun m => ∫ x, cutoff m x * u x) atTop (𝓝 (∫ x, u x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    (cutoff_smooth m).continuous.aestronglyMeasurable.mul i.1) i.norm
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cutoff m x from shellCut_nn _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (shellCut_le _ _)
  have q := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
    (radius_lim.smul_const x)
  have z : shellCut 0 (0 : Config n) = 1 :=
    (shellBump 0).one_of_mem_closedBall (by simp [energy,total,kinetic,shellBump])
  simpa only [cutoff,Function.comp_def,zero_smul,z,one_mul] using q.mul_const (u x)

/-- The integrated forward equation for compactly supported smooth tests
before mass normalization. -/
def WeakEquation (γ ε : ℝ) (χ : ℝ → ℝ) (T : ℝ) (F : ℝ → Config n → ℝ) : Prop :=
  ∀ φ : Config n → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ Icc 0 T,
    (∫ x, φ x * F t x) - (∫ x, φ x * F 0 x) =
      ∫ s in Ioc 0 t, ∫ x, regularized γ ε χ n φ x * F s x

/-- For mass conservation we need only the radial part of the weak equation. -/
theorem mass_of_radial (i : ∀ s ∈ Icc 0 T, Integrable (F s))
    (j : IntegrableOn (fun s => ∫ x, ‖F s x‖) (Ioc 0 T)) (ht : t ∈ Icc 0 T)
    (eq : ∀ m, (∫ x, cutoff m x * F t x) - (∫ x, cutoff m x * F 0 x) =
      ∫ s in Ioc 0 t, ∫ x, regularized γ ε χ n (cutoff m) x * F s x) :
    (∫ x, F t x) = ∫ x, F 0 x := by
  obtain ⟨C,c⟩ := (laplacian_compact (shellCut_support (n := n) 0)).exists_bound_of_continuous
    (laplacian_cont (shellCut_smooth 0))
  let M (s : ℝ) := ∫ x, ‖F s x‖
  let b (m : ℕ) := ‖ε‖ * (radius m ^ 2 * C)
  have k : IntegrableOn M (Ioc 0 t) := j.mono_set (Ioc_subset_Ioc_right ht.2)
  have bound (m : ℕ) :
      ‖(∫ x, cutoff m x * F t x) - (∫ x, cutoff m x * F 0 x)‖ ≤
        b m * ∫ s in Ioc 0 t, M s := by
    rw [eq,← integral_const_mul]
    apply norm_integral_le_of_norm_le (k.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold M
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((i s ⟨hs.1.le,hs.2.trans ht.2⟩).norm.const_mul _)
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,regularized_cutoff,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (c _) (sq_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have p := ((mass_cutoff (i t ht)).sub (mass_cutoff (i 0 (left_mem_Icc.mpr
    (ht.1.trans ht.2))))).norm
  have z : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] using
      (((radius_lim.pow 2).mul_const C).const_mul ‖ε‖)
  have h := le_of_tendsto_of_tendsto' p (z.mul_const _) bound
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  exact h

theorem WeakEquation.mass (h : WeakEquation γ ε χ T F) (i : ∀ s ∈ Icc 0 T, Integrable (F s))
    (j : IntegrableOn (fun s => ∫ x, ‖F s x‖) (Ioc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ x, F t x) = ∫ x, F 0 x :=
  mass_of_radial i j ht (fun m => h _ (cutoff_smooth m) (cutoff_compact m) t ht)

end KacLandau.Barrier
end

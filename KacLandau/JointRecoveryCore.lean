import KacLandau.JointRecoveryCutoff
import KacLandau.EntropyRootCore
import KacLandau.Maxwell

/-! # A compact core for arbitrary joint initial laws -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


open Entropy.Root
variable {C : ℝ} {P₁ : PDF (Config n)}

def core (m : ℕ) (P₁ : PDF (Config n)) (x : Config n) :=
  Barrier.cutoff m x ^ 2 * P₁ x

theorem cut_limit (x : Config n) :
    Tendsto (fun m => Barrier.cutoff m x) atTop (𝓝 1) := by
  have q := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
    (radius_lim.smul_const x)
  have z : shellCut 0 (0 : Config n) = 1 :=
    (shellBump 0).one_of_mem_closedBall (by simp [energy,total,kinetic,shellBump])
  simpa only [Barrier.cutoff,Function.comp_def,zero_smul,z] using q

theorem core_le (m) (P₁ : PDF (Config n)) (x) : core m P₁ x ∈ Icc 0 (P₁ x) :=
  ⟨mul_nonneg (sq_nonneg _) (P₁.nonneg _),
    mul_le_of_le_one_left (P₁.nonneg _) (pow_le_one₀ (shellCut_nn _ _) (shellCut_le _ _))⟩

theorem core_int (m) (P₁ : PDF (Config n)) : Integrable (core m P₁) :=
  P₁.int.mono_nonneg (((cutoff_smooth m).continuous.measurable.pow_const 2).mul
    P₁.meas).aestronglyMeasurable (ae_of_all _ fun x => (core_le m P₁ x).1)
    (ae_of_all _ fun x => (core_le m P₁ x).2)

theorem core_distance (P₁ : PDF (Config n)) :
    Tendsto (fun m => lOne (core m P₁ - P₁.val)) atTop (𝓝 0) := by
  unfold lOne
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence P₁.val
    (fun m => ((core_int m P₁).sub P₁.int).abs.1) P₁.int
    (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_abs,Pi.sub_apply,abs_of_nonpos (sub_nonpos.mpr (core_le m P₁ x).2)]
    linarith [(core_le m P₁ x).1]
  simpa only [Pi.sub_apply,core,one_pow,one_mul,sub_self,abs_zero] using
    ((((cut_limit x).pow 2).mul_const (P₁ x)).sub_const (P₁ x)).abs

def spread (m : ℕ) (P₁ : PDF (Config n)) := mollify m (core m P₁)

theorem spread_int (m) (P₁ : PDF (Config n)) : Integrable (spread m P₁) :=
  Entropy.Root.int m (core_int m P₁)

theorem spread_nn (m) (P₁ : PDF (Config n)) (x) : 0 ≤ spread m P₁ x :=
  nn m (fun y => (core_le m P₁ y).1) x

theorem spread_smooth (m) (P₁ : PDF (Config n)) : ContDiff ℝ ∞ (spread m P₁) :=
  Appendix.Restart.smooth_mollifier (core_int m P₁) m

theorem spread_support (m) (P₁ : PDF (Config n)) : HasCompactSupport (spread m P₁) := by
  have h : HasCompactSupport (core m P₁) := by
    refine HasCompactSupport.intro (cutoff_compact m).isCompact fun x hx => ?_
    simp [core,image_eq_zero_of_notMem_tsupport hx]
  exact h.convolution (ContinuousLinearMap.mul ℝ ℝ) (kernel_compact m)

theorem spread_bound (m) (b : ∀ᵐ x, P₁ x ≤ M) (x) : spread m P₁ x ≤ M := by
  refine (le_abs_self _).trans (Uniqueness.moll_bound m (core_int m P₁) ?_ x)
  filter_upwards [b] with y hy
  rw [abs_of_nonneg (core_le m P₁ y).1]
  exact (core_le m P₁ y).2.trans hy

theorem spread_distance (P₁ : PDF (Config n)) :
    Tendsto (fun m => lOne (spread m P₁ - P₁.val)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => lOne_nn _) (fun m => ?_) (by
    simpa only [add_zero] using (core_distance P₁).add (strong P₁.int))
  have a := ((spread_int m P₁).sub (Entropy.Root.int m P₁.int)).abs
  have b := ((Entropy.Root.int m P₁.int).sub P₁.int).abs
  refine le_trans ?_ (add_le_add_left (bound m (core_int m P₁) P₁.int) _)
  unfold lOne
  erw [← integral_add a b]
  exact integral_mono ((spread_int m P₁).sub P₁.int).abs (a.add b) fun _ => abs_sub_le _ _ _

end KacLandau.JointFisher.Recovery
end

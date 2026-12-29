import KacLandau.BarrierEnergy
import KacLandau.ViscosityLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Appendix A. Angular integration by parts and the variational dissipation

The first angular derivative is skew-adjoint for any continuous weight
constant on each collision orbit. The inequality below is the pointwise
dual bound for the squared logarithmic gradient with its density weight.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {f g w : Config n → ℝ} (l : Label n)

theorem tangent_cont (d : ContDiff ℝ 1 f) : Continuous (tangent l f) :=
  (d.continuous_fderiv (by decide)).clm_apply (firstV_cont l)

theorem tangent_zero {x : Config n} (h : x ∉ tsupport f) : tangent l f x = 0 := by
  have e : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => h (tsupport_fderiv_subset ℝ hx))
  simp [tangent,e]

theorem tangent_compact (k : HasCompactSupport f) : HasCompactSupport (tangent l f) :=
  HasCompactSupport.intro k.isCompact fun _ hx => tangent_zero l hx

theorem angular_integral_zero (c : Continuous w) (inv : ∀ s x, w (hit l s x) = w x)
    (d : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ x, w x * tangent l f x) = 0 := by
  obtain ⟨R,r⟩ := k.isCompact.bddAbove_image energy_cont.continuousOn
  let μ := (volume : Measure (Config n)).restrict (shell n R)
  let A (s : ℝ) (x : Config n) := w x * f (hit l s x)
  let D (s : ℝ) (x : Config n) := w x * tangent l f (hit l s x)
  have y (s : ℝ) : Continuous (hit l s) := continuous_collide _ _ _ _ _
  have a (s : ℝ) : Integrable (A s) μ := ContinuousOn.integrableOn_compact
    (shell_compact _ _) (c.mul (d.continuous.comp (y s))).continuousOn
  have v (s : ℝ) : (∫ x, A s x ∂μ) = ∫ x, w x * f x ∂μ := by
    have j : Integrable (fun x => w x * f x) μ :=
      ContinuousOn.integrableOn_compact (shell_compact _ _) (c.mul d.continuous).continuousOn
    simpa only [inv] using mp_int (hit_restrict l R s) j
  have b (s : ℝ) : Continuous (D s) := c.mul ((tangent_cont l d).comp (y s))
  obtain ⟨C,hC⟩ := (tangent_compact l k).exists_bound_of_continuous (tangent_cont l d)
  have i : Integrable (fun x => ‖w x‖ * C) μ :=
    ContinuousOn.integrableOn_compact (shell_compact _ _) (c.norm.mul continuous_const).continuousOn
  have z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D)
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun s => (a s).1) (a 0) (b 0).aestronglyMeasurable
    (ae_of_all _ fun x s _ => by
      unfold D
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    i (ae_of_all _ fun x s _ => ((d.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
      s (hit_deriv l x s)).const_mul (w x))).2
  rw [show (fun s => ∫ x, A s x ∂μ) = _ from funext v] at z
  have e := z.unique (hasDerivAt_const _ _)
  simp only [D,hit,collide_zero,μ] at e
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [tangent_zero l (fun h => hx (r (mem_image_of_mem energy h))),mul_zero])] at e

/-- Angular integration by parts for a compact test against a C¹ density. -/
theorem angular_ibp (c : Continuous w) (inv : ∀ s x, w (hit l s x) = w x)
    (d : ContDiff ℝ 1 f) (k : HasCompactSupport f) (e : ContDiff ℝ 1 g) :
    (∫ x, w x * tangent l f x * g x) = -∫ x, w x * f x * tangent l g x := by
  have j : Integrable (fun x => w x * tangent l f x * g x) :=
    ((c.mul (tangent_cont l d)).mul e.continuous).integrable_of_hasCompactSupport
      (tangent_compact l k).mul_left.mul_right
  have i : Integrable (fun x => w x * f x * tangent l g x) :=
    ((c.mul d.continuous).mul (tangent_cont l e)).integrable_of_hasCompactSupport
      k.mul_left.mul_right
  rw [eq_neg_iff_add_eq_zero,← integral_add j i]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (angular_integral_zero l c inv (d.mul e) k.mul_right)
  simp only [tangent,fderiv_fun_mul (d.differentiable one_ne_zero x)
    (e.differentiable one_ne_zero x),_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

def potential (l : Label n) (w f : Config n → ℝ) (x : Config n) :=
  w x * (-2 * tangent l f x - (f x)^2)

def square (l : Label n) (w g : Config n → ℝ) (x : Config n) :=
  w x * (tangent l g x)^2 / g x

theorem potential_cont (c : Continuous w) (d : ContDiff ℝ 1 f) :
    Continuous (potential l w f) :=
  c.mul (((tangent_cont l d).const_mul _).sub (d.continuous.pow _))

theorem potential_zero {x : Config n} (h : x ∉ tsupport f) : potential l w f x = 0 := by
  simp [potential,tangent_zero l h,image_eq_zero_of_notMem_tsupport h]

theorem potential_compact (k : HasCompactSupport f) : HasCompactSupport (potential l w f) :=
  HasCompactSupport.intro k.isCompact fun _ hx => potential_zero l hx

set_option maxHeartbeats 500000 in
theorem dual_bound (c : Continuous w) (inv : ∀ s x, w (hit l s x) = w x)
    (p : ∀ x, 0 ≤ w x) (d : ContDiff ℝ 1 f) (k : HasCompactSupport f)
    (e : ContDiff ℝ 1 g) (pos : ∀ x, 0 < g x) (i : Integrable (square l w g)) :
    (∫ x, potential l w f x * g x) ≤ ∫ x, square l w g x := by
  have a : Integrable (fun x => w x * tangent l f x * g x) :=
    ((c.mul (tangent_cont l d)).mul e.continuous).integrable_of_hasCompactSupport
      (tangent_compact l k).mul_left.mul_right
  have b : Integrable (fun x => w x * f x * tangent l g x) :=
    ((c.mul d.continuous).mul (tangent_cont l e)).integrable_of_hasCompactSupport
      k.mul_left.mul_right
  have k2 : HasCompactSupport (fun x => f x ^ 2) := k.comp_left (g := fun x : ℝ => x^2) (by simp)
  have j : Integrable (fun x => w x * f x ^ 2 * g x) :=
    ((c.mul (d.continuous.pow 2)).mul e.continuous).integrable_of_hasCompactSupport
      k2.mul_left.mul_right
  have r (x) : potential l w f x * g x =
      -2 * (w x * tangent l f x * g x) - w x * f x ^ 2 * g x := by unfold potential; ring
  simp_rw [r]
  rw [integral_sub (a.const_mul _) j,integral_const_mul,angular_ibp l c inv d k e,
    neg_mul_neg,← integral_const_mul,← integral_sub (b.const_mul _) j]
  refine integral_mono ((b.const_mul 2).sub' j) i fun x => ?_
  simp only [square]
  rw [le_div_iff₀ (pos x)]
  linarith [mul_nonneg (p x) (sq_nonneg (tangent l g x - f x * g x))]

end KacLandau.Barrier.Entropy
end

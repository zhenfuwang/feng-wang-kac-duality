import KacLandau.HardAngularBasic
import KacLandau.JointFisherClassical
import KacLandau.ParabolicKernel

/-! # A radial Fisher test for the displayed initial data in Appendix A

The two-particle field is the identity times a smooth energy cutoff,
rescaled to the radius of the constant background. Its variational payoff
depends only on total energy and is therefore invariant under collisions.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open JointFisher MaxwellMolecules

/-- Ordinary Cartesian Fisher integral without any probability normalization. -/
def rawFisher (F : Config 2 → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (∑ i : Index 2, (fderiv ℝ F x (unit i))^2 / F x)

private def bump : ℝ → ℝ := shellBump 9

private theorem bump_smooth : ContDiff ℝ ∞ bump := (shellBump 9).contDiff

private theorem bump_compact : HasCompactSupport bump := (shellBump 9).hasCompactSupport

def weight (r : ℝ) :=
  2 * (6 * bump r + 2 * r * deriv bump r) - bump r ^ 2 * r

theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have d : ContDiff ℝ ∞ (deriv bump) :=
    ((contDiff_succ_iff_deriv (n := ∞)).mp (by simpa using bump_smooth)).2.2
  have := bump_smooth
  unfold weight
  fun_prop

theorem weight_compact : HasCompactSupport weight := by
  have k : HasCompactSupport (fun r => bump r ^ 2) :=
    bump_compact.comp_left (g := fun a : ℝ => a^2) (by simp)
  exact ((bump_compact.mul_left.add bump_compact.deriv.mul_left).mul_left).sub k.mul_right

theorem weight_core {r : ℝ} (hr : r ∈ Icc (0:ℝ) 8) : 4 ≤ weight r := by
  have b : bump =ᶠ[𝓝 r] fun _ => 1 := by
    have p : r ∈ Metric.ball (0:ℝ) (shellBump 9).rIn := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
      norm_num [shellBump]
      linarith [hr.2]
    filter_upwards [Metric.isOpen_ball.mem_nhds p] with t ht
    exact (shellBump 9).one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  rw [weight,b.self_of_nhds,b.deriv_eq,deriv_const]
  linarith [hr.2]

private def coeff (ε r : ℝ) := ε^2 * bump (ε^2 * r)

private theorem coeff_smooth (ε : ℝ) : ContDiff ℝ ∞ (coeff ε) := by
  have := bump_smooth
  unfold coeff
  fun_prop

private theorem coeff_compact (ε : ℝ) : HasCompactSupport (coeff ε) := by
  by_cases p : ε = 0
  · rw [p,show coeff 0 = 0 by funext t; simp [coeff]]
    exact HasCompactSupport.zero
  exact (bump_compact.comp_smul (pow_ne_zero 2 p)).mul_left

def test (ε : ℝ) : Field 2 where
  val x := coeff ε (energy x) • x
  smooth := (((coeff_smooth ε).comp energy_smooth).smul contDiff_id).of_le (by simp)
  support := (Hard.energy_compact (coeff_compact ε)).smul_right

private theorem energy_ray (x : Config 2) : fderiv ℝ energy x x = 2 * energy x := by
  have e : energy ∘ (fun t : ℝ => t • x) = fun t => t^2 * energy x :=
    funext fun t => Barrier.Heat.energy_smul t x
  have u : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have v := ((energy_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 u)
  rw [e,one_smul] at v
  simpa using v.unique (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (energy x))

private theorem test_div (ε : ℝ) (x : Config 2) :
    JointFisher.div (test ε) x = 6 * coeff ε (energy x) +
      deriv (coeff ε) (energy x) * (2 * energy x) := by
  have u := (((coeff_smooth ε).differentiable (by simp) (energy x)).hasDerivAt.comp_hasFDerivAt
    x (energy_smooth.differentiable (by simp) x).hasFDerivAt)
  simp only [JointFisher.div,test]
  rw [fderiv_fun_smul (c := fun y => coeff ε (energy y)) u.differentiableAt
    (f := fun y => y) differentiableAt_id,fderiv_fun_id]
  change LinearMap.trace ℝ (Config 2) ((coeff ε (energy x) • LinearMap.id) +
    (fderiv ℝ (coeff ε ∘ energy) x).toLinearMap.smulRight x) = _
  rw [map_add,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight,u.fderiv]
  have f : Module.finrank ℝ (Config 2) = 6 := Barrier.Heat.rank_cfg 2
  simp only [f,ContinuousLinearMap.coe_coe,_root_.smul_apply,smul_eq_mul,energy_ray]
  norm_num
  ring

theorem test_integrand (ε : ℝ) (x : Config 2) :
    integrand (test ε) x = ε^2 * weight (ε^2 * energy x) := by
  have d (r : ℝ) : deriv (coeff ε) r = ε^2 * (deriv bump (ε^2*r) * ε^2) := by
    have q : HasDerivAt (fun t : ℝ => ε^2*t) (ε^2) r := by
      simpa using (hasDerivAt_id' r).const_mul (ε^2)
    exact (((bump_smooth.differentiable (by simp) (ε^2*r)).hasDerivAt.comp r q).const_mul _).deriv
  rw [integrand,test_div,d]
  simp only [test,Barrier.Heat.energy_smul,coeff,weight]
  ring

end KacLandau.Appendix.Printed
end

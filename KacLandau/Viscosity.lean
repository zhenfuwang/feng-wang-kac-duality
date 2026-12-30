import KacLandau.BarrierMass
import KacLandau.AngularIntegral

/-!
# Appendix A. Strong convergence of the regularized generators on tests

A uniform L¹ bound on a varying test would not by itself suffice for
weak-star passage. We prove convergence in L¹, including at γ = -3.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Barrier

structure Truncation (χ : ℝ → ℝ) : Prop where
  meas : Measurable χ
  unit : ∀ r, χ r ∈ Set.Icc 0 1
  far : ∀ r, 2 ≤ r → χ r = 1

variable {n : ℕ} {γ : ℝ} {χ : ℝ → ℝ} {φ : Config n → ℝ}

/-- Viscosity and cutoff parameters can approach zero at any rate. -/
structure Sizes (r : ℕ → ℝ) : Prop where
  range : ∀ j, r j ∈ Set.Ioc 0 1
  small : Tendsto r atTop (𝓝 0)

theorem radius_sizes : Sizes radius :=
  ⟨fun j => ⟨radius_pos j, div_le_self (by norm_num) (by simp)⟩, radius_lim⟩

theorem Sizes.select {r : ℕ → ℝ} (s : Sizes r) {κ : ℕ → ℕ} (k : Tendsto κ atTop atTop) :
    Sizes (r ∘ κ) := ⟨fun j => s.range (κ j), s.small.comp k⟩

namespace Sizes
variable {r : ℕ → ℝ} (s : Sizes r)
include s

theorem truncate_edge (h : Truncation χ) (i j : Fin n) (x : Config n) :
    Tendsto (fun m => χ (‖x i - x j‖ / r m) * edgeAction γ φ i j x)
      atTop (𝓝 (edgeAction γ φ i j x)) := by
  by_cases e : x i = x j
  · simp [edgeAction,e,pairOp,contract,dot]
  apply tendsto_const_nhds.congr'
  filter_upwards [s.small.eventually (gt_mem_nhds (half_pos (norm_sub_pos_iff.mpr e)))]
    with m hm
  rw [h.far _ ((le_div_iff₀ ((s.range m).1)).mpr (by linarith)),one_mul]

theorem regularized_limit (h : Truncation χ) (γ : ℝ) (φ : Config n → ℝ) (x : Config n) :
    Tendsto (fun m => regularized γ (r m) χ n φ x) atTop
      (𝓝 (landauMaster γ n φ x)) := by
  have e := (tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => s.truncate_edge (γ := γ) (φ := φ) h i j x)
  simpa only [zero_mul,add_zero,regularized,landauMaster,edgeAction] using
    (e.div_const (2 * (n:ℝ))).add (s.small.mul_const (laplacian φ x))

end Sizes

theorem test_majorant_of_range {ε : ℕ → ℝ} (hr : ∀ i, ε i ∈ Set.Ioc 0 1) (h : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ B : Config n → ℝ, Integrable B ∧ ∀ m,
      Integrable (regularized γ (ε m) χ n φ) ∧
      ∀ x, |regularized γ (ε m) χ n φ x| ≤ B x := by
  have dom := domain_of_orbits lo hi (d.continuous.integrable_of_hasCompactSupport k)
    (fun l => compact_orbit l φ d k)
  have j : Integrable (laplacian φ) := (laplacian_cont d).integrable_of_hasCompactSupport (laplacian_compact k)
  let B (x : Config n) := (∑ i, ∑ r, |edgeAction γ φ i r x|) / (2 * (n:ℝ)) + |laplacian φ x|
  refine ⟨B, ((integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun r _ => (dom.edge_integrable d i r).abs).div_const _).add j.abs,
    fun m => ?_⟩
  have b (x : Config n) (i r : Fin n) :
      |χ (‖x i - x r‖ / ε m) * edgeAction γ φ i r x| ≤ |edgeAction γ φ i r x| := by
    rw [abs_mul, abs_of_nonneg (h.unit _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (h.unit _).2
  constructor
  · refine (Integrable.div_const (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun r _ => ?_) _).add (j.const_mul _)
    exact (dom.edge_integrable d i r).bdd_mul
      (h.meas.comp (((measurable_pi_apply i).sub (measurable_pi_apply r)).norm.div_const
        (ε m))).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (h.unit _).1).le.trans (h.unit _).2)
  intro x
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (n:ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => b x i r))) (by positivity)
  rw [abs_mul, abs_of_pos ((hr m).1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hr m).2

namespace Sizes
variable {r : ℕ → ℝ} (s : Sizes r)
include s

theorem test_majorant (h : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ B : Config n → ℝ, Integrable B ∧ ∀ m,
      Integrable (regularized γ (r m) χ n φ) ∧
      ∀ x, |regularized γ (r m) χ n φ x| ≤ B x :=
  test_majorant_of_range s.range h lo hi d k

theorem regularized_lOne (h : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Tendsto (fun m => lOne (regularized γ (r m) χ n φ - landauMaster γ n φ))
      atTop (𝓝 0) := by
  obtain ⟨B,i,b⟩ := s.test_majorant h lo hi d k
  have j := (master_consistent lo hi n φ d k).int'
  unfold lOne
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => (((b m).1.sub j).abs).1) (i.add j.abs)
    (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((b m).2 x) le_rfl)
  simpa only [sub_self,abs_zero,Pi.sub_apply] using ((s.regularized_limit h γ φ x).sub_const
    (landauMaster γ n φ x)).abs

end Sizes

theorem truncate_edge (h : Truncation χ) (i j : Fin n) (x : Config n) :
    Tendsto (fun m => χ (‖x i - x j‖ / radius m) * edgeAction γ φ i j x)
      atTop (𝓝 (edgeAction γ φ i j x)) :=
  radius_sizes.truncate_edge h i j x

theorem regularized_limit (h : Truncation χ) (γ : ℝ) (φ : Config n → ℝ) (x : Config n) :
    Tendsto (fun m => regularized γ (radius m) χ n φ x) atTop
      (𝓝 (landauMaster γ n φ x)) :=
  radius_sizes.regularized_limit h γ φ x

theorem test_majorant (h : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ B : Config n → ℝ, Integrable B ∧ ∀ m,
      Integrable (regularized γ (radius m) χ n φ) ∧
      ∀ x, |regularized γ (radius m) χ n φ x| ≤ B x :=
  radius_sizes.test_majorant h lo hi d k

theorem regularized_lOne (h : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Tendsto (fun m => lOne (regularized γ (radius m) χ n φ - landauMaster γ n φ))
      atTop (𝓝 0) :=
  radius_sizes.regularized_lOne h lo hi d k

end KacLandau.Barrier
end

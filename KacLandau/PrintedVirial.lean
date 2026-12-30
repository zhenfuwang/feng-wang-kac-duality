import KacLandau.PrintedFlow
import KacLandau.PrintedLowerTest

/-! # Persistence of the large Fisher lower bound on bounded time intervals -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Barrier JointFisher

variable {γ ε T : ℝ} {χ : ℝ → ℝ} {F : Path}

def probe (x : Plane) := weight (energy x)
theorem probe_smooth : ContDiff ℝ 2 probe := (weight_smooth.comp energy_smooth).of_le (by simp)
theorem probe_compact : HasCompactSupport probe := Hard.energy_compact weight_compact

theorem tested (_p : 0 < ε) :
    ContDiff ℝ 2 (integrand (test ε)) ∧ HasCompactSupport (integrand (test ε)) ∧
    ∀ γ χ x, regularized γ ε χ 2 (integrand (test ε)) x =
      ε^5 * laplacian probe (ε • x) := by
  have h : integrand (test ε) = fun x => ε^2 * probe (ε • x) := by
    funext x
    rw [test_integrand,probe,Heat.energy_smul]
  have d : ContDiff ℝ 2 (fun x => probe (ε • x)) := probe_smooth.comp (contDiff_id.const_smul ε)
  have a : ContDiff ℝ 2 (integrand (test ε)) := h ▸ (contDiff_const.mul d)
  refine ⟨a,integrand_support _,fun γ χ x => ?_⟩
  have e (l : Label 2) : orbit l (integrand (test ε)) x = fun _ => integrand (test ε) x := by
    funext s
    simp only [orbit,test_integrand,scale_hit_energy]
  rw [regularized_angular _ _ _ a]
  simp only [angular,e,deriv_const',mul_zero,zero_div,Finset.sum_const_zero,zero_add]
  rw [h,laplacian_mul d,laplacian_rescale probe_smooth]
  ring

theorem payoff_change (f : Flow γ ε χ F) (p : 0 < ε) (q : 0 < T)
    {D : ℝ} (b : ∀ x, ‖laplacian probe x‖ ≤ D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(∫ x, F t x * integrand (test ε) x) - ∫ x, F 0 x * integrand (test ε) x| ≤
      ε^5 * D * (∫ x, F 0 x) * T := by
  obtain ⟨d,k,h⟩ := tested p
  rw [(f.eqn T q _ d k).2 t ht,add_sub_cancel_left,← Real.norm_eq_abs]
  have m := (norm_nonneg _).trans (b 0)
  refine (norm_setIntegral_le_of_norm_le_const (C := ε^5 * D * ∫ x, F 0 x)
    measure_Ioc_lt_top (fun r _ => ?_)).trans ?_
  · rw [← f.mass r,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((f.int r).const_mul _)
    refine ae_of_all _ fun x => ?_
    rw [h,norm_mul,norm_mul,Real.norm_of_nonneg (f.nn _ _),Real.norm_of_nonneg (pow_pos p 5).le,
      mul_comm (F r x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b _) (pow_pos p 5).le) (f.nn _ _)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by positivity) f.pos.le)

/-- A lower bound uniform in time, in the exponent, in the convolution
kernel and even in the particular transition between radii one and two. -/
theorem uniform_divergence (q : 0 < T) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {χ : ℝ → ℝ}, Continuous χ →
      (∀ r ∈ Icc (0:ℝ) 1, χ r = 0) → (∀ r, 0 ≤ r → χ r ∈ Icc (0:ℝ) 1) →
      (∀ r, 2 ≤ r → χ r = 1) → ∀ (P : PDF Velocity) {γ : ℝ} {F : Path},
      Flow γ ε χ F → F 0 = prod (printedInitial χ P.val ε) → ∀ t ∈ Icc 0 T,
      ENNReal.ofReal L < rawFisher (F t) := by
  obtain ⟨D,b⟩ := (laplacian_compact probe_compact).exists_bound_of_continuous
    (laplacian_cont probe_smooth)
  have v : Tendsto (fun ε : ℝ => ε^3*D*T) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun ε : ℝ => ε^3*D*T) := by fun_prop
    simpa [ContinuousWithinAt] using (c.continuousWithinAt (s := Ioi 0) (x := 0))
  let B := volume.real (Metric.ball (0:Velocity) 1)
  have w : Tendsto (fun ε : ℝ => B^2/2 * (ε⁻¹)^2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_inv_nhdsGT_zero).const_mul_atTop (half_pos (pow_pos ball_positive 2))
  filter_upwards [self_mem_nhdsWithin,test_mass_square,
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    w.eventually (eventually_gt_atTop (max L 0))] with ε (p : 0 < ε) hs ev ew
  intro χ a z u r P γ F f i t ht
  have h := hs a z u r P
  rw [← i,← raw_prod_mass,← i] at h
  have m := printed_mass_lower z u P.nonneg p (printed_integrable a u r P.int p)
  have g : B^2/2 * (ε⁻¹)^2 ≤ ε^2/2 * ∫ x, F 0 x := by
    rw [i,raw_prod_mass]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ball_positive.le (sq_nonneg _)) m 2) (by positivity : 0 ≤ ε^2/2))
    unfold B
    field_simp
  have l := payoff_change f p q b ht
  have s : ε^3*D*T < 1/2 := ev
  have o : max L 0 < ∫ x, F t x * integrand (test ε) x := by
    refine lt_of_lt_of_le (lt_of_lt_of_le ew g) ?_
    linarith only [h,(abs_le.mp l).1,
      mul_le_mul_of_nonneg_right s.le (mul_nonneg (sq_nonneg ε) f.pos.le)]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right _ _) o)).mpr
    (lt_of_le_of_lt (le_max_left _ _) o)) (test_le_rawFisher ((f.smooth t ht.1).of_le (by simp))
      (f.int t) (f.nn t) (f.pos.trans_eq (f.mass t).symm) _)

end KacLandau.Appendix.Printed
end

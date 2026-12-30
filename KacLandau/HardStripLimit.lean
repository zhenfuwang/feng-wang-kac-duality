import KacLandau.HardAngularNull
import KacLandau.HardStripField

/-! # Vanishing lower order terms in the thin layer -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open JointFisher

variable {M : ℝ} {κ : ℝ → ℝ}

theorem strip_error (v : Field 2) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P : PDF (Config 2), (∀ x, P x ≤ M) →
      Integrable (remainder h v) P.prob ∧ |∫ x, remainder h v x ∂P.prob| < 1 := by
  have cd : Continuous (JointFisher.div v) := by
    let L : (Config 2 →L[ℝ] Config 2) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (Config 2)).comp (ContinuousLinearMap.coeLM ℝ)
    exact L.continuous_of_finiteDimensional.comp (v.smooth.continuous_fderiv (by decide))
  have kd : HasCompactSupport (JointFisher.div v) :=
    (v.support.fderiv ℝ).comp_left (g := fun A : Config 2 →L[ℝ] Config 2 =>
      LinearMap.trace ℝ (Config 2) A.toLinearMap) (by simp)
  have ce := energy_cont.comp v.smooth.continuous
  have ke : HasCompactSupport (energy ∘ v.val) :=
    v.support.comp_left (by simp [energy,total,kinetic])
  have cr (h) : Continuous (remainder h v) := by
    have a := (strip_smooth h).continuous.comp s_smooth.continuous
    exact (continuous_const.mul (a.mul cd)).sub ((a.pow 2).mul ce)
  have kr (h) : HasCompactSupport (remainder h v) :=
    kd.mul_left.mul_left.sub ke.mul_left
  let g (h : ℝ) (x : Config 2) := |remainder h v x|
  let b (x : Config 2) := 2 * |JointFisher.div v x| + energy (v.val x)
  have ib : Integrable b :=
    (((cd.integrable_of_hasCompactSupport kd).abs).const_mul 2).add
      (ce.integrable_of_hasCompactSupport ke)
  have hg (h x) : ‖g h x‖ ≤ b x := by
    change ‖|remainder h v x|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs,remainder]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (strip_bound _ _))
        (by norm_num)
    · rw [abs_mul,abs_pow,abs_of_nonneg (energy_nn _)]
      exact mul_le_of_le_one_left (energy_nn _)
        (pow_le_one₀ (abs_nonneg _) (strip_bound _ _))
  have lim : Tendsto (fun h => ∫ x, g h x) (𝓝[>] 0) (𝓝 0) := by
    have l := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] 0) (F := g) (f := fun _ => 0) b
      (.of_forall fun h => (cr h).abs.aestronglyMeasurable)
      (.of_forall fun h => ae_of_all _ (hg h)) ib (s_ae.mono fun x hx => by
        apply tendsto_const_nhds.congr'
        filter_upwards [strip_away hx] with h hh
        simp [g,remainder,hh])
    simpa using l
  have l : Tendsto (fun h => M * ∫ x, g h x) (𝓝[>] 0) (𝓝 0) := by
    simpa using lim.const_mul M
  filter_upwards [l.eventually (gt_mem_nhds zero_lt_one)] with h hh
  intro P cap
  have i : Integrable (remainder h v) P.prob := (cr h).integrable_of_hasCompactSupport (kr h)
  refine ⟨i,lt_of_le_of_lt (abs_integral_le_integral_abs.trans ?_) hh⟩
  rw [PDF.expect,← integral_const_mul]
  exact integral_mono (P.expect_int.mp i.abs)
    (((cr h).integrable_of_hasCompactSupport (kr h)).abs.const_mul M)
    (fun x => mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _))

/-- A fixed mismatch between the two ramps forces the information above
any prescribed finite level, uniformly over laws with the same density cap. -/
theorem strip_jump (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    {c C : ℝ} (p : 0 < c) (q : 0 < C) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P : PDF (Config 2), (∀ x, P x ≤ M) →
      c/4 ≤ (∫ x, quad κ (innerRamp h) x ∂P.prob) -
        ∫ x, quad κ (outerRamp h) x ∂P.prob →
      ENNReal.ofReal C < P.jointFisher := by
  let a := 2*(C+2)/c
  have ap : 0 < a := by unfold a; positivity
  have ac : 2*a*(c/4) = C+2 := by unfold a; field_simp; ring
  filter_upwards [strip_error (dilation d k a) M] with h hh
  intro P b gap
  obtain ⟨i,e⟩ := hh P b
  have u : Integrable (quad κ (innerRamp h)) P.prob :=
    (quad_smooth d (inner_smooth h)).continuous.integrable_of_hasCompactSupport (quad_compact k _)
  have w : Integrable (quad κ (outerRamp h)) P.prob :=
    (quad_smooth d (outer_smooth h)).continuous.integrable_of_hasCompactSupport (quad_compact k _)
  by_contra! l
  have z := (JointFisher.le_iff q.le).mp l (localField h (dilation d k a))
  simp_rw [strip_identity] at z
  rw [integral_add ((u.sub' w).const_mul (2*a)) i,integral_const_mul,integral_sub u w] at z
  linarith only [z,ac,(abs_lt.mp e).1,mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 2*a)]

end KacLandau.Hard
end

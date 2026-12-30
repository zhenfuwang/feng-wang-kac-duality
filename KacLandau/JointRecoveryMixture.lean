import KacLandau.JointRecoveryConvolution

/-! # Normalization and two-sided Gaussian bounds for the recovery sequence -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open Entropy.Root
open Appendix.Restart (gaussianLaw gauss_cap gauss_pos gauss_smooth)
variable {C : ℝ} {R : PDF (Config n)}


theorem spread_area (R : PDF (Config n)) (m : ℕ) : (∫ x, spread m R x) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (spread_nn m R),?_⟩
  rw [spread,mass _ (core_int m R),← R.mass]
  exact integral_mono (core_int m R) R.int (fun x => (core_le _ _ _).2)

theorem area_limit (R : PDF (Config n)) :
    Tendsto (fun m => ∫ x, spread m R x) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (spread_distance R)
  rw [Real.dist_eq,← R.mass,← integral_sub' (spread_int m R) R.int]
  exact abs_integral_le_integral_abs

def missing (R : PDF (Config n)) (m : ℕ) :=
  1-(1-radius m)*(∫ x, spread m R x)

theorem remaining (m) : 1 - radius m ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (radius_sizes.range m).2,sub_le_self _ (radius_pos _).le⟩

theorem missing_range (R : PDF (Config n)) (m : ℕ) : missing R m ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr ((mul_le_of_le_one_right (remaining m).1 (spread_area R m).2).trans_lt
      (sub_lt_self _ (radius_pos m))),
    sub_le_self _ (mul_nonneg (remaining m).1 (spread_area R m).1)⟩

theorem missing_limit (R : PDF (Config n)) : Tendsto (missing R) atTop (𝓝 0) := by
  unfold missing
  simpa only [sub_zero,one_mul,sub_self] using
    (((radius_lim.const_sub 1).mul (area_limit R)).const_sub 1)

def approxLaw (R : PDF (Config n)) (m : ℕ) : PDF (Config n) where
  val x := (1-radius m)*spread m R x + missing R m*gaussianLaw n x
  meas := (measurable_const.mul (spread_smooth m R).continuous.measurable).add
    (measurable_const.mul (gaussianLaw n).meas)
  nonneg x := add_nonneg (mul_nonneg (remaining m).1 (spread_nn m R _))
    (mul_nonneg (missing_range R m).1.le (gauss_pos x).le)
  int := ((spread_int m R).const_mul _).add ((gaussianLaw n).int.const_mul _)
  mass := by
    rw [integral_add ((spread_int m R).const_mul _) ((gaussianLaw n).int.const_mul _),
      integral_const_mul,integral_const_mul,(gaussianLaw n).mass,mul_one,missing,add_sub_cancel]

theorem law_smooth (R : PDF (Config n)) (m) : ContDiff ℝ ∞ (approxLaw R m).val :=
  (contDiff_const.mul (spread_smooth _ _)).add (contDiff_const.mul (gauss_smooth n))

theorem law_bound (b : ∀ᵐ x, R x ≤ M) (m x) : approxLaw R m x ≤ M + Equilibrium.cap^n :=
  add_le_add ((mul_le_of_le_one_left (spread_nn _ _ _) (remaining m).2).trans (spread_bound _ b _))
    ((mul_le_of_le_one_left (gauss_pos x).le (missing_range _ _).2).trans (gauss_cap _))

theorem law_gaussian (R : PDF (Config n)) (m : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ ∀ x, c * Equilibrium.law.tensor n x ≤ approxLaw R m x ∧
      approxLaw R m x ≤ A * Equilibrium.law.tensor n x := by
  have k : HasCompactSupport (fun x => spread m R x * (gaussianLaw n x)⁻¹) :=
    (spread_support m R).mul_right
  obtain ⟨A,q⟩ := k.exists_bound_of_continuous ((spread_smooth m R).continuous.mul
    ((gauss_smooth n).continuous.inv₀ (fun x => (gauss_pos x).ne')))
  refine ⟨missing R m,A+missing R m,(missing_range _ _).1,fun x =>
    ⟨le_add_of_nonneg_left (mul_nonneg (remaining m).1 (spread_nn m R x)),?_⟩⟩
  have y : spread m R x ≤ A * gaussianLaw n x := by
    rw [← div_le_iff₀ (gauss_pos x),div_eq_mul_inv]
    exact (le_abs_self _).trans (q x)
  rw [add_mul]
  exact add_le_add ((mul_le_of_le_one_left (spread_nn _ _ _) (remaining m).2).trans y) le_rfl

end KacLandau.JointFisher.Recovery
end

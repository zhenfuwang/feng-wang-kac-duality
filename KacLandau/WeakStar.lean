import KacLandau.Variance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak-star pairings for a time-dependent reference law

The spatial measure may vary with time. A test lies in L² of the spatial
measure at almost every time and its spatial norm is integrable in time.
For the scalar time integral we require measurability of the pairing.
The proof supplies its integrability from a uniform estimate on U.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X]

private theorem spatial_pair_bound {ν : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ‖∫ x, a x * b x ∂ν‖ ≤ √(∫ x, a x ^ 2 ∂ν) * √(∫ x, b x ^ 2 ∂ν) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (μ := ν) (by simpa only [ENNReal.ofReal_ofNat] using ha)
    (by simpa only [ENNReal.ofReal_ofNat] using hb)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

/-- The duality test for weak-star convergence to zero with varying spatial
law. We work on the eventual tail of the sequence so that finitely many
undefined particle levels may be filled in arbitrarily. -/
def WeakStarZero (T : ℝ) (μ : ℝ → Measure X) (U : ℕ → ℝ → X → ℝ) : Prop :=
  ∀ g : ℝ → X → ℝ,
    (∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (g t) 2 (μ t)) →
    IntegrableOn (fun t => √(∫ x, g t x ^ 2 ∂μ t)) (Icc 0 T) →
    (∀ᶠ n in atTop, AEStronglyMeasurable (fun t => ∫ x, U n t x * g t x ∂μ t)
      (volume.restrict (Icc 0 T))) →
    (∀ᶠ n in atTop, IntegrableOn (fun t => ∫ x, U n t x * g t x ∂μ t) (Icc 0 T)) ∧
    Tendsto (fun n => ∫ t in Icc 0 T, ∫ x, U n t x * g t x ∂μ t) atTop (𝓝 0)

/-- Uniform convergence of the spatial squared norms implies vanishing
against every admissible test in L¹ of time with values in spatial L². -/
theorem weak_star_of_uniform_sq {T : ℝ} {μ : ℝ → Measure X} {U : ℕ → ℝ → X → ℝ}
    (hu : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (U n t) 2 (μ t))
    (h : TendstoUniformlyOn (fun n t => ∫ x, U n t x ^ 2 ∂μ t)
      (fun _ => 0) atTop (Icc 0 T)) :
    WeakStarZero T μ U := by
  intro g hg hi hm
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  let G (t) := √(∫ x, g t x ^ 2 ∂μ t)
  let F (n : ℕ) (t : ℝ) := ∫ x, U n t x * g t x ∂μ t
  have a : Integrable G ν := hi
  have estimate (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop,
      Integrable (F n) ν ∧ ‖∫ t, F n t ∂ν‖ ≤ δ * ∫ t, G t ∂ν := by
    filter_upwards [hu, hm, Metric.tendstoUniformlyOn_iff.mp h (δ^2) (sq_pos_of_pos hd)]
      with n hn mn un
    have b : ∀ᵐ t ∂ν, ‖F n t‖ ≤ δ * G t := by
      filter_upwards [hn, hg, ae_restrict_mem measurableSet_Icc] with t lt gt ht
      have d := un t ht
      rw [dist_comm, Real.dist_eq, sub_zero] at d
      refine (spatial_pair_bound lt gt).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      exact Real.sqrt_le_iff.mpr ⟨hd.le, (le_abs_self _).trans d.le⟩
    have j := (a.const_mul δ).mono' mn b
    refine ⟨j, (norm_integral_le_integral_norm _).trans ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae j.norm (a.const_mul _) b
  refine ⟨(estimate 1 one_pos).mono fun _ hn => hn.1, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let C := ∫ t, G t ∂ν
  have c : 0 ≤ C := integral_nonneg fun _ => Real.sqrt_nonneg _
  let δ := ε / (C + 1)
  have hd : 0 < δ := div_pos he (by linarith)
  filter_upwards [estimate δ hd] with n hn
  rw [dist_zero_right]
  refine hn.2.trans_lt ?_
  change δ * C < ε
  have e : δ * (C + 1) = ε := div_mul_cancel₀ ε (by linarith)
  linarith

end KacLandau
end

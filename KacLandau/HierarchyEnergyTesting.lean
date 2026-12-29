import KacLandau.HierarchyEnergyBalance

/-!
# Testing the weighted equation at a fixed time

At time t keep the test C(t) fixed. Subtract twice its pairing from the
energy and add the squared norm of this fixed test against the moving
weight. The result has minimum zero at t. This proves the energy derivative
without taking a time derivative of C inside the spatial integral.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy

variable {n : ℕ} {t T : ℝ} {f : Curve} {a : ScalarField}
    {C : Levels} {ψ : Config n → ℝ}

private theorem lOne_test {X : Type*} [MeasureSpace X]
    {p : ℝ → X → ℝ} {d w : X → ℝ} {K : ℝ}
    (i : ∀ s, Integrable (p s)) (j : Integrable d) (r : L1DerivAt p d t)
    (m : Measurable w) (b : ∀ x, ‖w x‖ ≤ K) :
    HasDerivAt (fun s => ∫ x, p s x * w x) (∫ x, d x * w x) t := by
  have bound := ae_of_all (volume : Measure X) b
  have mw {g : X → ℝ} (h : Integrable g) := h.mul_bdd m.aestronglyMeasurable bound
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have z := r.mul_const K
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) z
  let q := (s-t)⁻¹ • (p s - p t) - d
  have qi : Integrable q := (((i s).sub (i t)).smul _).sub j
  have e : slope (fun u => ∫ x, p u x * w x) t s - (∫ x, d x * w x) =
      ∫ x, q x * w x := by
    rw [slope_def_field,← integral_sub (mw (i s)) (mw (i t)),← integral_div,
      ← integral_sub (((mw (i s)).sub' (mw (i t))).div_const _) (mw j)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring)
  rw [e]
  change _ ≤ lOne q * K
  rw [lOne,← integral_mul_const]
  refine norm_integral_le_of_norm_le (qi.abs.mul_const _) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)

/-- The derivative of the tensor weight tested on a fixed product. -/
def weightVariation (P : PDF Velocity) (a : Velocity → ℝ) {n : ℕ}
    (u v : Config n → ℝ) :=
  ∫ x, tensorDot n P.val a x * (u x * v x)

theorem fixed_square (h : Regular f a) (ht : 0 < t) (m : Measurable ψ)
    {B : ℝ} (b : ∀ x, ‖ψ x‖ ≤ B) :
    HasDerivAt (fun s => normSq (f s).prob ψ) (weightVariation (f t) (a t) ψ ψ) t := by
  obtain ⟨j,r⟩ := h.tensor ht n
  have z := lOne_test (fun s => ((f s).tensor n).int) j r (m.mul m)
    (fun x => (norm_mul _ _).le.trans (mul_le_mul (b x) (b x) (norm_nonneg _)
      ((norm_nonneg _).trans (b x))))
  simpa only [normSq,← PDF.prob_tensor,PDF.expect,sq,weightVariation,Pi.mul_apply] using z

/-- Bilinear pairing with a spatial test independent of the time variable. -/
def testPair (f : Curve) (C : Levels) (n : ℕ) (ψ : Config n → ℝ) (t : ℝ) :=
  ∫ x, C n t x * ψ x ∂law n (f t).prob

private theorem square_error_nonneg {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {u v : Config n → ℝ} (hu : MemLp u 2 (law n μ)) (hv : MemLp v 2 (law n μ)) :
    0 ≤ normSq μ u - 2 * (∫ x, u x * v x ∂law n μ) + normSq μ v := by
  have i : Integrable (fun x => u x * v x) (law n μ) := hu.integrable_mul hv
  unfold normSq
  rw [← integral_const_mul,← integral_sub hu.integrable_sq (i.const_mul _),
    ← integral_add (hu.integrable_sq.sub' (i.const_mul _)) hv.integrable_sq]
  exact integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith only [sq_nonneg (u x - v x)]

/-- Derivative of the energy obtained by the fixed-test argument. -/
theorem derivative_of_testPair (h : Regular f a) (ht : t ∈ Ioo 0 T)
    (spatial : ∀ s ∈ Icc 0 T, MemLp (C n s) 2 (law n (f s).prob))
    (m : Measurable (C n t)) {B : ℝ} (b : ∀ x, ‖C n t x‖ ≤ B)
    (de : DifferentiableAt ℝ (levelEnergy f C n) t)
    {A : ℝ} (dp : HasDerivAt (testPair f C n (C n t)) A t) :
    HasDerivAt (levelEnergy f C n)
      (2 * A - weightVariation (f t) (a t) (C n t) (C n t)) t := by
  have df := (de.hasDerivAt.fun_sub (dp.const_mul 2)).fun_add (fixed_square h ht.1 m b)
  have mn : IsLocalMin (fun s => levelEnergy f C n s - 2 * testPair f C n (C n t) s +
      normSq (f s).prob (C n t)) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have z : testPair f C n (C n t) t = levelEnergy f C n t := by
      simp only [testPair,levelEnergy,normSq,sq]
    rw [z,show normSq (f t).prob (C n t) = levelEnergy f C n t from rfl,
      show levelEnergy f C n t - 2 * levelEnergy f C n t + levelEnergy f C n t = 0 by ring]
    exact square_error_nonneg (spatial _ hs)
      (MemLp.of_bound m.aestronglyMeasurable B (ae_of_all _ b))
  exact de.hasDerivAt.congr_deriv (by linarith only [mn.hasDerivAt_eq_zero df])

end KacLandau.Hierarchy
end

import KacLandau.HierarchyPhysicalForce
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Extending convergence of uniformly bounded pairings from smooth tests -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness
variable {γ M L : ℝ} {P : PDF Velocity} {n : ℕ} {u w : Config (n+1) → ℝ}

section
variable {E : Type} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

theorem smooth_pairings {g : ℕ → E → ℝ} {B : ℝ}
    (r : ∀ k, MemLp (g k) 2 μ)
    (b : ∀ k, (∫ z, g k z ^ 2 ∂μ) ≤ B)
    (h : ∀ q : E → ℝ, HasCompactSupport q → ContDiff ℝ 2 q →
      CauchySeq (fun k => ∫ z, g k z * q z ∂μ)) {v : E → ℝ} (j : MemLp v 2 μ) :
    CauchySeq (fun k => ∫ z, g k z * v z ∂μ) := by
  refine Metric.cauchySeq_iff.mpr fun ε p => ?_
  have a := Real.sqrt_nonneg B
  let δ := ε / (4 * (√B + 1))
  have pδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,t,d,l⟩ := j.exist_eLpNorm_sub_le (by norm_num) (by norm_num) pδ
  have z : MemLp q 2 μ := d.continuous.memLp_of_hasCompactSupport t
  have y := j.sub z
  have w : (∫ x, (v - q) x ^ 2 ∂μ) = ‖y.toLp (v - q)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [y.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have e : √(∫ x, (v - q) x ^ 2 ∂μ) ≤ δ := by
    rw [w,Real.sqrt_sq (norm_nonneg _),Lp.norm_def,eLpNorm_congr_ae y.coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans_eq (ENNReal.toReal_ofReal pδ.le)
  have c (k) : dist (∫ x, g k x * v x ∂μ) (∫ x, g k x * q x ∂μ) ≤ ε / 4 := by
    rw [Real.dist_eq,← integral_sub (f := fun x => g k x * v x) (g := fun x => g k x * q x)
      ((r k).integrable_mul j) ((r k).integrable_mul z)]
    simp only [← mul_sub]
    refine (Frame.pairing_bound (r k) y).trans ((mul_le_mul (Real.sqrt_le_sqrt (b k)) e
      (Real.sqrt_nonneg _) a).trans ?_)
    unfold δ
    field_simp
    linarith
  obtain ⟨N,f⟩ := Metric.cauchySeq_iff.mp (h q t (d.of_le (by norm_num)))
    (ε / 2) (by positivity)
  refine ⟨N,fun k hk l hl => ?_⟩
  exact lt_of_le_of_lt (dist_triangle _ (∫ x, g k x * q x ∂μ) _)
    (lt_of_le_of_lt (add_le_add (c k) (dist_triangle _ (∫ x, g l x * q x ∂μ) _))
      (by rw [dist_comm (∫ x, g l x * q x ∂μ)]; linarith [f k hk l hl,c l]))
end

end KacLandau.Hierarchy.Exchange.Physical
end

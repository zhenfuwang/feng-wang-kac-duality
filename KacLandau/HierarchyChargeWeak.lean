import KacLandau.HierarchyChargeLimit

/-! # Weak compactness on an arbitrary weighted product -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open scoped RealInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {B : ℝ} {V : ℕ → X → ℝ}

theorem inner_weighted {u v : X → ℝ} (i : MemLp u 2 μ) (j : MemLp v 2 μ) :
    ⟪i.toLp u,j.toLp v⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((i.coeFn_toLp.and j.coeFn_toLp).mono fun x h => by
    simp only [Real.inner_apply,h.1,h.2])

theorem weighted_cluster (p : 0 ≤ B) (h : ∀ j, MemLp (V j) 2 μ ∧ (∫ x, V j x ^ 2 ∂μ) ≤ B) :
    ∃ w, Measurable w ∧ MemLp w 2 μ ∧ (∫ x, w x ^ 2 ∂μ) ≤ B ∧ ∀ g : X → ℝ, MemLp g 2 μ →
      Tendsto (fun j => ∫ x, V j x * g x ∂μ) subnet (𝓝 (∫ x, w x * g x ∂μ)) := by
  let q (j) := (h j).1.toLp (V j)
  have b (j) : ‖q j‖ ≤ √(B) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,inner_weighted]
    simpa only [sq] using (h j).2
  obtain ⟨F,l⟩ := hilbert_subnet b
  have m : ‖F‖ ≤ √(B) := by
    have j := le_of_tendsto' (l F).abs fun i =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at j
    rcases (norm_nonneg F).eq_or_lt with e|e
    · rw [← e]; positivity
    exact le_of_mul_le_mul_right j e
  refine ⟨F,(Lp.stronglyMeasurable _).measurable,Lp.memLp _,?_,fun g hg => ?_⟩
  · have j := pow_le_pow_left₀ (norm_nonneg _) m 2
    rw [Real.sq_sqrt (show 0 ≤ B from p),← real_inner_self_eq_norm_sq,L2.inner_def] at j
    simpa only [Real.inner_apply,sq] using j
  have r := l (hg.toLp g)
  have e : ⟪F,hg.toLp g⟫ = ∫ x, F x * g x ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx])
  rw [e] at r
  exact r.congr fun j => inner_weighted (h j).1 hg


end KacLandau.Hierarchy.Exchange
end

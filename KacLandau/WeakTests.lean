import KacLandau.WeakEquation

/-! # Convergence of bounded densities tested against integrable functions -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {ι : Type*} {l : Filter ι} {F : ι → PDF X} {P : PDF X} {M : ℝ}

/-- Distributional convergence on the spatial variables. -/
def WeakTests (F : ι → PDF X) (l : Filter ι) (P : PDF X) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun t => ∫ x, φ x ∂(F t).prob) l (𝓝 (∫ x, φ x ∂P.prob))

theorem WeakTests.extend (w : WeakTests F l P) (m : 0 < M)
    (k : ∀ᶠ t in l, ∀ᵐ x, F t x ≤ M) (p : ∀ᵐ x, P x ≤ M)
    {g : X → ℝ} (i : Integrable g) :
    Tendsto (fun t => ∫ x, g x ∂(F t).prob) l (𝓝 (∫ x, g x ∂P.prob)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨φ,c,d,h⟩ := lOne_approx i (show 0 < ε/4/M by positivity)
  have est (Q : PDF X) (b : ∀ᵐ x, Q x ≤ M) :
      dist (∫ x, g x ∂Q.prob) (∫ x, φ x ∂Q.prob) ≤ ε/4 := by
    obtain ⟨a⟩ := Scheme.Start.exists_of_cap b (hc := m)
    rw [Real.dist_eq,a.expect,a.expect,← mul_sub,abs_mul,abs_of_pos m]
    exact (mul_le_mul_of_nonneg_left
      ((pair_diff i (d.continuous.integrable_of_hasCompactSupport c) a.test).trans h)
      m.le).trans_eq (mul_div_cancel₀ _ m.ne')
  filter_upwards [k,(Metric.tendsto_nhds.mp (w φ d c)) _ (half_pos he)] with t ht hφ
  exact (dist_triangle _ (∫ x, φ x ∂(F t).prob) _).trans_lt
    ((add_le_add (est _ ht) (dist_triangle _ (∫ x, φ x ∂P.prob) _)).trans_lt
      (by linarith only [hφ,est _ p,dist_comm (∫ x, g x ∂P.prob) (∫ x, φ x ∂P.prob)]))

end KacLandau
end

import KacLandau.HierarchyTimeTest
import KacLandau.HierarchyAdjointIdentity
import KacLandau.HierarchyRegularSequence

/-! # The fourteen spatial contractions and the signed terminal trace

Write the pair terms directly with the Cartesian operator on the
weighted test density. The ordered kernel and score terms use the
moving product probability. All conclusions concern the same dual. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Hierarchy
open Duality Compactness Rows Scaling

variable {T γ M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble} {k : ℕ} {φ : Velocity → ℝ}
    {A : ℝ} {R : ℕ}

def integrals (γ T : ℝ) (f : Curve) (a : ScalarField) (p q : Fin R)
    (U : ℝ → Config R → ℝ) (v : Levels) : Data R
  | .edge i j, s => ∫ t in Icc 0 T, ∫ x, v s.card t (x ∘ Rows.slot s) *
      edgeAction γ (fun y => U t y * (f t).tensor R y) i j x
  | .kernel, s => ∫ t in Icc 0 T, ∫ x, v s.card t (x ∘ Rows.slot s) *
      (U t x * directedKernel γ (f t) (a t) (x p,x q)) ∂law R (f t).prob
  | .score, s => ∫ t in Icc 0 T, ∫ x, v s.card t (x ∘ Rows.slot s) *
      (U t x * score (f t) (a t) (x p)) ∂law R (f t).prob

theorem integrals_eq (h : Reference γ f a) (p q : Fin R) {U : ℝ → Config R → ℝ}
    (u : SmoothTest U) (v : Levels) :
    integrals γ T f a p q U v = spatialTable f T (Rows.adjoint γ f a p q U) v := by
  funext j s
  cases j with
  | edge i l => exact (adjoint_edge_table (T := T) h p q (fun _ ht => u.smooth _ ht.1) v s i l).symm
  | kernel => rfl
  | score => rfl

theorem hierarchy_integrals (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (z : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < A) (b : ∀ v, |φ v| ≤ A) :
    let C := traceProfile ((∫ v, φ v ∂(f T).prob)^k)
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      TestsLimit f T (physical k A W) id C ∧
      JointRepresentatives γ T f a (physical k A W) (A^k) ∧
      Trace.Integrated γ T f a C ∧ VariationalSolution γ T f a C ∧
      (∀ n, ContDiff ℝ ∞ (fun z : ℝ × Config n => C n z.1 z.2)) ∧
      (∀ n, Tendsto (fun N => ∫ x, (terminalScaled (f T).prob k φ n N x -
        C n T x)^2 ∂law n (f T).prob) atTop (𝓝 0)) ∧
      (∀ n, TendstoUniformlyOn (fun (N : ℕ) t =>
        ∫ x, (Compactness.scaled f (physical k A W) n N t x - C n t x)^2 ∂law n (f t).prob)
          (fun _ => 0) atTop (Icc 0 T)) ∧
      ∀ (R : ℕ) (p q : Fin R) (s : Labels R), p ∉ s → q ∉ s → p ≠ q →
        ∀ U : ℝ → Config R → ℝ, SmoothTest U → ∀ l : Term,
          Tendsto (fun N => rescale s.card N
            (termsOf p q s (integrals γ T f a p q U (unscaled f (physical k A W) N))) l)
              atTop (𝓝 0) := by
  intro C
  obtain ⟨W,y,r,w,e⟩ := fourteen_limits h sys info moment z hk d bp b
  have j : Integrable φ (f T).prob := (integrable_const A).mono'
    d.measurable.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b x))
  have ref := h.reference moment
  refine ⟨W,y,w,representatives_of_tests ref.toRegular w,trace_integrated _ _ _ _ _,
    trace_variational _ _ _ _ _,trace_smooth _,strong_trace T f k j b,r,
    fun R p q s hp hq ne U u l => ?_⟩
  simp_rw [integrals_eq ref p q u]
  exact e R p q s hp hq ne U u l

end KacLandau.Hierarchy
end

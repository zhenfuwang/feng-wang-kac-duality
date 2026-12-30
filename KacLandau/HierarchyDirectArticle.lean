import KacLandau.HierarchyDirectDual

/-! # Theorem 1.1 via the finite hierarchy and the signed gradient estimate -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {W : ∀ N, ℝ → Test (Config N)}

theorem _root_.KacLandau.Article.theorem_1_1_hierarchy {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    WeakChaos (fun n => F n T) (f T) := by
  intro k _ φ d c
  obtain ⟨A,j⟩ := c.exists_bound_of_continuous d.continuous
  let B := max 1 A
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have b (v) : |φ v| ≤ B := (Real.norm_eq_abs _).symm.le.trans ((j v).trans (le_max_right _ _))
  let g := fun y : Config k => ∏ i, φ (y i)
  have gm : Measurable g := Finset.measurable_fun_prod _ fun i _ =>
    d.continuous.measurable.comp (measurable_pi_apply i)
  have gi (P : PDF (Config k)) : Integrable (fun x => P x * g x) := by
    apply P.expect_int.mp
    refine (integrable_const (B^k)).mono' gm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    unfold g
    rw [Real.norm_eq_abs, Finset.abs_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (φ (y i)))
      (fun i _ => b (y i))
  have l := (marginal h sys info moment p k d.continuous bp b).sub_const
    ((∫ x, φ x ∂(f T).prob)^k)
  rw [sub_self] at l
  apply l.congr
  intro n
  have y : (∫ x, (f T).tensor k x * g x) = (∫ x, φ x ∂(f T).prob)^k := by
    rw [← PDF.expect,PDF.prob_tensor]
    unfold law g
    rw [integral_fintype_prod_eq_pow φ,Fintype.card_fin]
  rw [PDF.expect,← y,← integral_sub (gi _) (gi _)]
  exact integral_congr_ae (ae_of_all _ fun _ => (sub_mul _ _ _).symm)

end KacLandau.Hierarchy.Exchange.Identify
end

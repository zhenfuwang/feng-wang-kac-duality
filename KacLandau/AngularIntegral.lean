import KacLandau.Master

/-! # Integrability of individual collision terms -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau
variable {n : ℕ} {γ : ℝ} {φ : Config n → ℝ}

def angularTerm (γ : ℝ) (l : Label n) (φ : Config n → ℝ) (x : Config n) :=
  ‖rel l x‖ ^ γ * angular l φ x

theorem Domain.angular_integrable (h : Domain γ φ) (d : ContDiff ℝ 2 φ) (l : Label n) :
    Integrable (angularTerm γ l φ) := by
  obtain ⟨B,i,b⟩ := h.bound l
  have m : Measurable (angularTerm γ l φ) := by
    have c : Continuous (angular l φ) := by
      have e : angular l φ = curvature l φ := funext fun x => angular_eq l φ x d
      rw [e]
      exact curvature_cont l φ d
    have y : Continuous (rel l) := (continuous_apply _).sub (continuous_apply _)
    exact (y.norm.measurable.pow_const γ).mul c.measurable
  refine i.mono' m.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  obtain ⟨p,q,k,r⟩ := b x
  rw [Real.norm_eq_abs,angularTerm,angular,k.eq,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact r 0

def edgeAction (γ : ℝ) (φ : Config n → ℝ) (i j : Fin n) (x : Config n) :=
  pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x)

theorem Domain.edge_integrable (h : Domain γ φ) (d : ContDiff ℝ 2 φ) (i j : Fin n) :
    Integrable (edgeAction γ φ i j) := by
  have e : edgeAction γ φ i j = fun x => 2 * ∑ a : Axis, ∑ b : Axis,
      angularTerm γ (i,j,a,b) φ x := by
    funext x
    have eq (a b : Axis) : angular (i,j,a,b) φ x =
        jet (x i - x j) a b (relGrad i j φ x) (relHess i j φ x) := by
      rw [angular_eq _ _ _ d]
      exact jet_eval (kick i j) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) _ _ _
    simp only [angularTerm,eq,rel,jet_sum,edgeAction]
    ring
  rw [e]
  exact (integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => h.angular_integrable d (i,j,a,b)).const_mul _

end KacLandau
end

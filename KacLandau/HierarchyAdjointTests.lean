import KacLandau.HierarchyTestDerivative

/-! # The full adjoint test is admissible after projection

This includes both terms with derivatives of the spatial test in
the inner and mixed blocks, for every interaction exponent. -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.Hierarchy.Rows
variable {R : ℕ} {T γ M L : ℝ} {p q i j : Fin R}
    {f : Curve} {a : ScalarField} {U : ℝ → Config R → ℝ}

theorem SmoothTest.grad_mul (u : SmoothTest U) (i j : Fin R) (k : Axis) (c : ℝ) :
    Joint (fun t x => c * relGrad i j (U t) x k) := by
  have m := u.grad i j k
  unfold Joint at *
  exact measurable_const.mul m

theorem cross_test (h : Horizon γ T M L f a) (info : FiniteFisher γ (f 0)) (z : 0 < T)
    (d : i ≠ j) (u : SmoothTest U) (p q : Fin R) (k l : Axis) (c : ℝ) :
    PairTest f T (fun t x => (c * relGrad p q (U t) x l) * cross γ (f t) k l (x i,x j)) := by
  have r := h.ref.toRegular
  obtain ⟨_,_,_,b,_⟩ := u.first_bound p q l c
  exact ((cross_square h z info d k l).times r (u.grad_mul p q l c) b).test r

theorem weightedEdge_test (h : Horizon γ T M L f a) (info : FiniteFisher γ (f 0)) (z : 0 < T)
    (d : i ≠ j) (u : SmoothTest U) :
    PairTest f T (fun t => weightedEdge γ (f t) i j (U t)) := by
  have r := h.ref.toRegular
  obtain ⟨C,b⟩ := u.bounded
  have y := pull_pair d (joint_ratio r γ) (h.cost_integrable z info)
  unfold weightedEdge
  refine PairTest.add r (PairTest.add r ((y.times r u.meas b).test r) ?_) ?_
  · refine PairTest.sum r _ fun k => ?_
    obtain ⟨_,_,p,l,e⟩ := u.first_bound i j k 2
    exact drift_test h d k (u.grad_mul i j k 2) p l e
  refine PairTest.sum r _ fun k => PairTest.sum r _ fun l => ?_
  obtain ⟨_,e⟩ := u.second_bound i j k l
  exact PairTest.add r (PairTest.add r
    (((diffusion_square h d k l).times r (u.hess i j k l) e).test r)
    (cross_test h info z d u i j k l 2)) (cross_test h info z d.symm u i j k l (-2))

theorem adjoint_test (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T) (d : p ≠ q) (u : SmoothTest U) (k : Kind R) :
    PairTest f T (adjoint γ f a p q U k) := by
  obtain ⟨_,_,r⟩ := (h.reference moment).horizon moment T
  have g := r.ref.toRegular
  have y := weights h info moment z d k
  obtain ⟨_,b⟩ := u.bounded
  cases k with
  | edge i j =>
    by_cases e : i = j
    · rw [adjoint,ite_eq_left e]
      exact Square.test ⟨measurable_const,ae_of_all _ fun _ => MemLp.zero,by simp⟩ g
    rw [adjoint,ite_eq_right e]
    exact weightedEdge_test r info z e u
  | kernel => exact (y.times g u.meas b).test g
  | score => exact (y.times g u.meas b).test g

end KacLandau.Hierarchy.Rows
end

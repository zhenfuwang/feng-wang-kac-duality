import KacLandau.HierarchyProjectedTest

/-! # The three singular weights of Lemma 4.2

Projection can remove zero, one or two labels in the kernel and score
terms. We check the space-time condition before projection. No pointwise
bound on the singular weights is needed. -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Rows

variable {R : ℕ} {γ T M : ℝ} {f : Curve} {a : ScalarField} {i j : Fin R}

theorem joint_pdf (h : Regular f a) : Joint (fun t => (f t).val) :=
  joint_of_cont h.rap.time (fun _ _ => (f _).meas)

theorem joint_ratio (h : Regular f a) (γ : ℝ) :
    Joint (fun t => ratio γ (f t)) := by
  have r := joint_of_cont (H := fun s (z : Velocity × Velocity) =>
    raw γ (f s).val z.1 z.2) (by
      intro t ht z
      have e (x) := h.rap.time t ht x
      have j (i) (x) : ContinuousAt (fun s => grad (f s).val x i) t := (h.time_dx i).time t ht x
      have l (i j) (x) := (h.time_hess i j).time t ht x
      unfold raw pairOp contract dot pairHess pairGrad
      fun_prop) (fun _ p => (h.profile p).raw_meas γ)
  have v := joint_pdf h
  unfold Joint at *
  exact r.div ((v.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (v.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem joint_score (h : Regular f a) : Joint (fun t => score (f t) (a t)) := by
  have b := joint_of_cont h.dt.time (fun t ht => (h.dt.space _ ht).measurable)
  have d := joint_pdf h
  unfold Joint at *
  exact b.div d

theorem joint_directed (h : Regular f a) (γ : ℝ) :
    Joint (fun t => directedKernel γ (f t) (a t)) := by
  have b := joint_of_cont (H := fun t => directedHessian γ (f t)) (by
    intro t ht z
    have e (i j) := (h.time_hess i j).time t ht z.1
    unfold directedHessian contract
    fun_prop) (by
      intro t ht
      have e (i j) := ((h.profile ht).hess i j).cont.measurable
      unfold directedHessian contract
      fun_prop)
  have q := joint_ratio h γ
  have v := joint_pdf h
  have y := joint_score h
  unfold Joint at *
  have k : Measurable (fun z : ℝ × (Velocity × Velocity) => (z.1,z.2.1)) := by fun_prop
  have d := b.div (v.comp k)
  exact (y.comp k).sub (((q.add d).sub (d.comp
    (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))).div_const 2)

theorem pull_pair {V : ℝ → Velocity × Velocity → ℝ} (d : i ≠ j) (m : Joint V)
    (h : Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * V z.1 z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume)) :
    Square f T (fun t x => V t (x i,x j)) := by
  have b : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun z => V t z ^ 2)
      ((f t).prob.prod (f t).prob) :=
    h.prod_right_ae.mono fun t ht => (f t).expect_pair_int.mpr ht
  refine ⟨?_,?_,?_⟩
  · unfold Joint at *
    exact m.comp (measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_snd)))
  · filter_upwards [b,ae_restrict_mem measurableSet_Ioc] with t ht et
    exact ((memLp_two_iff_integrable_sq (m.at_time et.1).aestronglyMeasurable).mpr ht
      ).comp_measurePreserving (mp_pair (f t).prob d)
  refine h.integral_prod_left.congr ?_
  filter_upwards [b] with t ht
  exact ((f t).expect_pair _).symm.trans (mp_int (mp_pair (f t).prob d) ht).symm

theorem pull_score (h : Regular f a) (i : Fin R)
    (b : Integrable (fun z : ℝ × Velocity =>
      f z.1 z.2 * score (f z.1) (a z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume)) :
    Square f T (fun t x => score (f t) (a t) (x i)) := by
  have m := joint_score h
  have k : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Integrable (fun z => score (f t) (a t) z ^ 2) (f t).prob :=
    b.prod_right_ae.mono fun t ht => (f t).expect_int.mpr ht
  refine ⟨?_,?_,?_⟩
  · unfold Joint at *
    exact m.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · filter_upwards [k,ae_restrict_mem measurableSet_Ioc] with t ht et
    exact ((memLp_two_iff_integrable_sq (m.at_time et.1).aestronglyMeasurable).mpr ht
      ).comp_measurePreserving (mp_eval (f t).prob i)
  refine b.integral_prod_left.congr ?_
  filter_upwards [k] with t ht
  exact ((f t).expect _).symm.trans (mp_int (mp_eval (f t).prob i) ht).symm

def weightField (γ : ℝ) (f : Curve) (a : ScalarField) (p q : Fin R) :
    Kind R → ℝ → Config R → ℝ
  | .edge i j => if i = j then fun _ _ => 0 else fun t x => ratio γ (f t) (x i,x j)
  | .kernel => fun t x => directedKernel γ (f t) (a t) (x p,x q)
  | .score => fun t x => score (f t) (a t) (x p)

theorem weights (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (d : i ≠ j) (k : Kind R) : Square f T (weightField γ f a i j k) := by
  obtain ⟨A,B,r⟩ := (h.reference moment).horizon moment T
  have g := r.ref.toRegular
  cases k with
  | edge x y =>
    by_cases e : x = y
    · rw [weightField,ite_eq_left e]
      exact ⟨measurable_const,ae_of_all _ fun _ => MemLp.zero,by simp⟩
    rw [weightField,ite_eq_right e]
    exact pull_pair e (joint_ratio g γ) (r.cost_integrable p info)
  | kernel => exact pull_pair d (joint_directed g γ) (r.directed_integrable p info)
  | score => exact pull_score g i (r.score_integrable p info).1

end KacLandau.Hierarchy.Rows
end

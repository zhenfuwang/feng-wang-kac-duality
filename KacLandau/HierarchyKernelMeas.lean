import KacLandau.HierarchyProjectionField

/-! # Time measurability of both ordered contractions in Lemma 4.5 -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.Hierarchy.Bridge

variable {γ M : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}
  {u : ℝ → Config n → ℝ} {v : ℝ → Config (n+2) → ℝ}

private theorem contraction_meas (h : Regular f a) (γ : ℝ)
    {H : ℝ → (Velocity × Velocity) × Config n → ℝ} (j : Rows.Joint H) :
    Measurable (fun t : Ioi (0:ℝ) =>
      ∫ z, directedKernel γ (f t) (a t) z *
        (∫ x, H t (z,x) ∂law n (f t).prob) ∂(f t).prob.prod (f t).prob) := by
  have d := Rows.joint_directed h γ
  have b := Rows.joint_tensor h n
  have p := Rows.joint_pdf h
  unfold Rows.Joint at *
  let G (r : (ℝ × (Velocity × Velocity)) × Config n) :=
    (f (posTime r.1.1)).tensor n r.2 * H (posTime r.1.1) (r.1.2,r.2)
  have w : Measurable G :=
    (b.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (j.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have y := w.stronglyMeasurable.integral_prod_right' (ν := volume)
  have q := ((p.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (p.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul (d.mul y.measurable)
  have l := (q.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert l.comp (show Measurable (fun t : Ioi (0:ℝ) => t.val) from measurable_subtype_coe) using 1
  funext t
  simp only [Function.comp_apply,Pi.mul_apply,G,posTime_eq t.property,PDF.expect_pair,← PDF.prob_tensor,
    PDF.expect]

private theorem prepend_meas (n : ℕ) :
    Measurable (fun z : Velocity × Config n => prependVelocity z.1 z.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) 0).symm.measurable

theorem same_meas (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (c : Rows.Joint u) :
    Measurable (fun t : Ioi (0:ℝ) =>
      sameLevel (f t.val).prob (directedKernel γ (f t.val) (a t.val)) (u t.val)) := by
  cases n with
  | zero => simp only [sameLevel]; exact measurable_const
  | succ n =>
    simp only [sameLevel]
    refine contraction_meas (h.reference mom).toRegular γ
      (H := fun t z => u t (prependVelocity z.1.1 z.2) * u t (prependVelocity z.1.2 z.2)) ?_
    unfold Rows.Joint at *
    exact (c.comp (measurable_fst.prodMk ((prepend_meas n).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))).mul
      (c.comp (measurable_fst.prodMk ((prepend_meas n).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))))

theorem higher_meas (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (c : Rows.Joint u) (d : Rows.Joint v) :
    Measurable (fun t : Ioi (0:ℝ) =>
      higherLevel (f t.val).prob (directedKernel γ (f t.val) (a t.val)) (u t.val) (v t.val)) := by
  refine contraction_meas (h.reference mom).toRegular γ
    (H := fun t z => u t z.2 * v t (prependVelocity z.1.1 (prependVelocity z.1.2 z.2))) ?_
  unfold Rows.Joint at *
  exact (c.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
    (d.comp (measurable_fst.prodMk ((prepend_meas (n+1)).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        ((prepend_meas n).comp ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))))))

end KacLandau.Hierarchy.Bridge
end

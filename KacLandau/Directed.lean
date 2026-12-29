import KacLandau.DirectedBound
import KacLandau.DirectedCentering
import KacLandau.StrongTrace

/-!
# Feng–Wang, Proposition 2.2

The two-particle estimate uses the decomposition of the ordered kernel into
the score, the symmetric collision ratio and a difference of Hessian terms.
The one-particle estimate follows by projection of the collision ratio.
The diagonal is computed from the pointwise formula for V_f. Restriction
to the diagonal would not be defined on an L² class on the product space.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau

variable {γ T M N : ℝ} {f : Curve} {a : ScalarField}

namespace Regular

variable (h : Regular f a)
include h

/-- Measurability in time and space, also for the first coordinate of a pair. -/
theorem density_score_meas {X : Type*} [MeasurableSpace X] {r : X → Velocity}
    (m : Measurable r) (T : ℝ) (ν : Measure X) [SFinite ν] :
    AEMeasurable (fun z : ℝ × X => f z.1 (r z.2)) ((volume.restrict (Ioc 0 T)).prod ν) ∧
    AEMeasurable (fun z : ℝ × X => score (f z.1) (a z.1) (r z.2))
      ((volume.restrict (Ioc 0 T)).prod ν) := by
  have p := positive_meas (u := fun s x => f s (r x))
    (fun t ht x => h.rap.time t ht (r x)) (fun t _ => (f t).meas.comp m) T ν
  have q := positive_meas (u := fun s x => a s (r x))
    (fun t ht x => h.dt.time t ht (r x)) (fun t ht => (h.dt.space t ht).measurable.comp m) T ν
  exact ⟨p.aemeasurable,q.aemeasurable.div p.aemeasurable⟩

theorem directed_meas (γ T : ℝ) :
    AEStronglyMeasurable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * directedKernel γ (f z.1) (a z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let ν := (volume : Measure (Velocity × Velocity))
  obtain ⟨v,u⟩ := h.density_score_meas measurable_fst T ν
  have w := (h.density_score_meas measurable_snd T ν).1
  have d : AEMeasurable (fun z : ℝ × (Velocity × Velocity) => directedRatio γ (f z.1) z.2)
      (μ.prod ν) := by
    refine (positive_meas (u := fun s => directedHessian γ (f s)) ?_ ?_ T ν).aemeasurable.div v
    · intro t ht z
      have e (i j) := (h.time_hess i j).time t ht z.1
      unfold directedHessian contract
      fun_prop
    · intro t ht
      have e (i j) := ((h.profile ht).hess i j).cont.measurable
      unfold directedHessian contract
      fun_prop
  have b := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure Velocity)) (ν := (volume : Measure Velocity)))
  have k := (d.aestronglyMeasurable.comp_measurePreserving b).aemeasurable
  have q : AEMeasurable (fun z : ℝ × (Velocity × Velocity) => ratio γ (f z.1) z.2)
      (μ.prod ν) := by
    refine (positive_meas
      (u := fun s (z : Velocity × Velocity) => raw γ (f s).val z.1 z.2)
      ?_ (fun _ p => (h.profile p).raw_meas γ) T ν).aemeasurable.div (v.mul w)
    intro t ht z
    have e (x) := h.rap.time t ht x
    have j (i) (x) : ContinuousAt (fun s => grad (f s).val x i) t := (h.time_dx i).time t ht x
    have l (i j) (x) := (h.time_hess i j).time t ht x
    unfold raw pairOp contract dot pairHess pairGrad
    fun_prop
  exact ((v.mul w).mul ((u.sub (((q.add d).sub k).div_const 2)).pow_const 2)).aestronglyMeasurable

end Regular

namespace Horizon

variable (h : Horizon γ T M N f a) (p : 0 < T) (u : FiniteFisher γ (f 0))
include h p u

theorem score_integrable :
    Integrable (fun z : ℝ × Velocity => f z.1 z.2 * score (f z.1) (a z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * score (f z.1) (a z.1) z.2.1 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have i := h.cost_integrable p u
  have c : IntegrableOn (fun s => cost γ (f s)) (Ioc 0 T) := i.integral_prod_left
  have k : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Integrable (fun v => score (f s) (a s) v ^ 2) (f s).prob ∧
      (∫ v, score (f s) (a s) v ^ 2 ∂(f s).prob) ≤ cost γ (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,i.prod_right_ae] with s hs js
    have j : Integrable (fun z => ratio γ (f s) z ^ 2) ((f s).prob.prod (f s).prob) :=
      (f s).expect_pair_int.mpr js
    have g := (memLp_two_iff_integrable_sq
      ((h.ref.profile hs.1).meas γ).aestronglyMeasurable).mpr j
    have y := square_projection (g.integrable (by norm_num)) j
      (marginal_ratio (h.ref.support hs.1) (h.ref.marginal hs.1))
    exact ⟨y.1,y.2.trans_eq ((f s).expect_pair _)⟩
  constructor
  · obtain ⟨v,d⟩ := h.ref.density_score_meas (measurable_id (α := Velocity)) T volume
    refine (prod_bound (v.mul (d.pow_const 2)).aestronglyMeasurable
      (fun _ => mul_nonneg (PDF.nonneg _ _) (sq_nonneg _)) c ?_).1
    filter_upwards [k] with s hs
    exact ⟨(f s).expect_int.mp hs.1,((f s).expect _).symm.le.trans hs.2⟩
  let ν := (volume : Measure (Velocity × Velocity))
  obtain ⟨v,d⟩ := h.ref.density_score_meas measurable_fst T ν
  have w := (h.ref.density_score_meas measurable_snd T ν).1
  refine (prod_bound ((v.mul w).mul (d.pow_const 2)).aestronglyMeasurable
    (fun _ => mul_nonneg (mul_nonneg (PDF.nonneg _ _) (PDF.nonneg _ _)) (sq_nonneg _)) c ?_).1
  filter_upwards [k] with s hs
  exact ⟨(f s).expect_pair_int.mp (hs.1.comp_fst (f s).prob),
    ((f s).expect_pair _).symm.le.trans ((mp_int measurePreserving_fst hs.1).le.trans hs.2)⟩

omit h p u in
theorem directed_sq (u q d e : ℝ) :
    (u - (q + d - e) / 2)^2 ≤ 2 * (u^2 + q^2 + d^2 + e^2) := by
  linarith only [sq_diff u ((q + d - e) / 2),sq_diff (q + d) e,sq_pair q d,sq_nonneg e]

theorem directed_integrable :
    Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * directedKernel γ (f z.1) (a z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have d := h.directedRatio_integrable p u
  have b := (MeasurePreserving.id (volume.restrict (Ioc 0 T))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure Velocity)) (ν := (volume : Measure Velocity)))
  have j := b.integrable_comp_of_integrable d
  have g := ((((h.score_integrable p u).2.fun_add (h.cost_integrable p u)).fun_add d).fun_add j)
  refine (g.const_mul 2).mono_nonneg (h.ref.directed_meas γ T)
    (ae_of_all _ fun _ => mul_nonneg (mul_nonneg (PDF.nonneg _ _) (PDF.nonneg _ _))
      (sq_nonneg _)) (ae_of_all _ fun z => ?_)
  let P := f z.1
  let v := z.2.1
  let w := z.2.2
  change P v * P w * directedKernel γ P (a z.1) (v,w) ^ 2 ≤
    2 * (P v * P w * score P (a z.1) v ^ 2 + P v * P w * ratio γ P (v,w) ^ 2 +
      P v * P w * directedRatio γ P (v,w) ^ 2 + P w * P v * directedRatio γ P (w,v) ^ 2)
  rw [mul_comm (P w) (P v),← mul_add,← mul_add,← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (directed_sq _ _ _ _) (mul_nonneg (P.nonneg _) (P.nonneg _))

end Horizon

/-- Proposition 2.2. Both squares are integrable in space-time. In particular
the spatial L² norm of V_f belongs to L¹ in time on every finite interval.
The point t = 0 is irrelevant to all three Lebesgue integrals. -/
theorem Article.proposition_2_2 (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * directedKernel γ (f z.1) (a z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    Integrable (fun z : ℝ × Velocity =>
      f z.1 z.2 * directedKernel γ (f z.1) (a z.1) (z.2,z.2) ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    IntegrableOn (fun t => √(∫ z : Velocity × Velocity,
      f t z.1 * f t z.2 * directedKernel γ (f t) (a t) z ^ 2)) (Ioc 0 T) := by
  obtain ⟨A,B,r⟩ := (h.reference moment).horizon moment T
  have i := r.directed_integrable p info
  refine ⟨i,?_,?_⟩
  · simp only [directedKernel_diag]
    exact (r.score_integrable p info).1
  have j : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have k := i.integral_prod_left
  refine (j.fun_add k).mono_nonneg k.aemeasurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun t => ?_)
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg one_pos.le
    (integral_nonneg fun _ => mul_nonneg (mul_nonneg (PDF.nonneg _ _) (PDF.nonneg _ _))
      (sq_nonneg _)),by nlinarith [sq_nonneg ((∫ z : Velocity × Velocity,
        f t z.1 * f t z.2 * directedKernel γ (f t) (a t) z ^ 2) + 1/2)]⟩

end KacLandau
end

import KacLandau.HierarchyChargeForm

/-! # Integrable rates after integrating both exchange derivatives by parts -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}

def first (P : PDF Velocity) (b : Velocity → ℝ) (z : Velocity × Velocity) := score P b z.1

def control (γ M L : ℝ) (P : PDF Velocity) (b : Velocity → ℝ) :=
  price M L + rate P.prob (first P b) + rate P.prob (directedRatio γ P) +
    rate P.prob (directedKernel γ P b)

theorem rate_int {V : ℝ → Velocity × Velocity → ℝ}
    (i : Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * V z.1 z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume)) :
    IntegrableOn (fun t => rate (f t).prob (V t)) (Ioc 0 T) := by
  simp only [rate,PDF.expect_pair]
  have j : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have k := i.integral_prod_left
  refine (j.fun_add k).mono_nonneg k.aemeasurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun t => ?_)
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg one_pos.le
    (integral_nonneg fun _ => mul_nonneg (mul_nonneg (PDF.nonneg _ _) (PDF.nonneg _ _))
      (sq_nonneg _)),by nlinarith [sq_nonneg ((∫ z : Velocity × Velocity,
        f t z.1 * f t z.2 * V t z ^ 2) + 1/2)]⟩

structure Good (γ M L : ℝ) (P : PDF Velocity) (b : Velocity → ℝ) : Prop where
  density : Slice γ M L P
  one : MemLp (first P b) 2 (P.prob.prod P.prob)
  two : MemLp (directedRatio γ P) 2 (P.prob.prod P.prob)
  interaction : MemLp (directedKernel γ P b) 2 (P.prob.prod P.prob)

theorem rates (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) :
    ∃ U W, IntegrableOn (fun t => control γ U W (f t) (a t)) (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, 0 ≤ control γ U W (f t) (a t)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U W (f t) (a t) := by
  obtain ⟨U,W,r⟩ := (h.reference mom).horizon mom T
  have x := (r.score_integrable tp info).2
  have y := r.directedRatio_integrable tp info
  have ⟨k,m⟩ := interaction_control h info mom tp
  have c : Integrable (fun _ => price U W) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨U,W,((c.fun_add (rate_int (V := fun t => first (f t) (a t)) x)).fun_add
    (rate_int (V := fun t => directedRatio γ (f t)) y)).fun_add k,fun t ht => ?_,?_⟩
  · have z := price_nn (r.slice (Ioc_subset_Icc_self ht))
    unfold control rate
    positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioc,x.prod_right_ae,y.prod_right_ae,m] with t ht b d e
  have s := h.reference mom
  have j (k l) := ((s.profile ht.1).hess k l).cont.measurable
  have t' := (s.dt.space t ht.1).measurable
  refine ⟨r.slice (Ioc_subset_Icc_self ht),?_,?_,e⟩
  · have i : Measurable (first (f t) (a t)) := by unfold first score; fun_prop
    exact (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr ((f t).expect_pair_int.mpr b)
  · have i : Measurable (directedRatio γ (f t)) := by
      unfold directedRatio directedHessian contract
      fun_prop
    exact (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr ((f t).expect_pair_int.mpr d)

end KacLandau.Hierarchy.Exchange
end

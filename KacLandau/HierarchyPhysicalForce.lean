import KacLandau.HierarchyPhysicalDual

/-! # Square integrability of the physical source in the moving weighted law -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


theorem rate_two {V : ℝ → Velocity × Velocity → ℝ}
    (i : Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * V z.1 z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume)) :
    MemLp (fun t => rate (f t).prob (V t)) 2 (volume.restrict (Ioc 0 T)) := by
  simp only [rate,PDF.expect_pair]
  have k := i.integral_prod_left
  refine (memLp_two_iff_integrable_sq k.aemeasurable.sqrt.aestronglyMeasurable).mpr
    (k.congr (ae_of_all _ fun t => (Real.sq_sqrt ?_).symm))
  exact integral_nonneg fun _ => mul_nonneg (mul_nonneg (PDF.nonneg _ _) (PDF.nonneg _ _))
    (sq_nonneg _)

theorem rates_two (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) :
    ∃ U W, MemLp (fun t => control γ U W (f t) (a t)) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U W (f t) (a t) := by
  obtain ⟨U,W,r⟩ := (h.reference mom).horizon mom T
  have x := (r.score_integrable tp info).2
  have y := r.directedRatio_integrable tp info
  have m := (interaction_control h info mom tp).2
  have c : MemLp (fun _ => price U W) 2 (volume.restrict (Ioc 0 T)) := memLp_const _
  refine ⟨U,W,((c.add (rate_two (V := fun t => first (f t) (a t)) x)).add
    (rate_two (V := fun t => directedRatio γ (f t)) y)).add
    (rate_two (V := fun t => directedKernel γ (f t) (a t)) (Article.proposition_2_2 h info mom tp).1),?_⟩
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


def Represents (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (g : ℝ → Config (n+1) → ℝ) :=
  ∀ᵐ t ∂times T, ∀ ψ : Config (n+1) → ℝ, Measurable ψ → HasCompactSupport ψ →
    (∃ B, ∀ x, ‖ψ x‖ ≤ B) →
    (∫ x, ψ x * g t x ∂law (n+1) (f t).prob) =
      source γ (f t) (a t) (v (n+1) t) ψ (v (n+1+2) t)

theorem forcing_lp {g : ℝ → Config (n+1) → ℝ}
    (q : Represents γ T f a v g) (mg : Rows.Joint g)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) :
    MemLp (lift f g) 2 (space (n+1) T) := by
  obtain ⟨U,W,l,e⟩ := rates_two h info mom tp
  let Y := fun t => control γ U W (f t) (a t) * ((2*(((n+1:ℕ):ℝ))+2)*|A|)
  have i : MemLp Y 2 (volume.restrict (Ioc 0 T)) := l.mul_const _
  have z : ∀ᵐ t ∂times T, MemLp (fun x => lift f g (t,x)) 2 volume ∧
      Compactness.mass volume (lift f g) t ≤ (Y t)^2 := by
    have x := cap_bound cap (n+1)
    have y := cap_bound cap (n+1+2)
    have r := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at x y r e
    filter_upwards [r,x,y,e,q,sp (n+1),sp (n+1+2)] with t ht b c d w j k
    have u : MemLp (g t) 2 (law (n+1) (f t).prob) ∧ normSq (f t).prob (g t) ≤ Y t ^ 2 := by
      apply recover_norm (mg.at_time ht.1)
      intro ψ mψ kψ bψ
      rw [w _ mψ kψ bψ]
      obtain ⟨B,r⟩ := bψ
      exact source_norm d ((m _).at_time ht.1) j
        (MemLp.of_bound mψ.aestronglyMeasurable B (ae_of_all _ r)) k b.2 c.2
    exact ⟨lift_slice f g t (mg.at_time ht.1) u.1,(lift_mass f g t).le.trans u.2⟩
  have b := Rows.lift_meas (T := T) (h.reference mom).toRegular mg
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at b i
  apply (memLp_two_iff_integrable_sq b).mpr
  refine (integrable_prod_iff (b.aemeasurable.pow_const 2).aestronglyMeasurable).mpr
    ⟨z.mono fun _ h => h.1.integrable_sq,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact i.integrable_sq.mono_nonneg (mass_meas b)
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) (z.mono fun _ h => h.2)

end Physical

end KacLandau.Hierarchy.Exchange
end

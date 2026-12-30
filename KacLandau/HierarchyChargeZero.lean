import KacLandau.HierarchyChargeDistribution
import KacLandau.HierarchyTrace

/-! # Uniqueness at level zero from the scalar terminal equation -/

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

def zerothRate (γ : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (t : ℝ) :=
  √(2:ℝ) * higherLevel (f t).prob (directedKernel γ (f t) (a t))
    (fun _ : Config 0 => (1:ℝ)) (v 2 t)

theorem zeroth_integrable (tp : 0 < T) (m : Rows.Joint (v 0))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) :
    IntervalIntegrable (fun t => v 0 t 0) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le]
  have q : Measurable (fun t : ℝ => v 0 (posTime t) 0) :=
    m.comp (measurable_id.prodMk (measurable_const (a := (0:Config 0))))
  refine (integrableOn_const measure_Ioc_lt_top.ne :
    IntegrableOn (fun _ => |A|) (Ioc 0 T)).integrable.mono' (q.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [posTime_eq ht.1]
  filter_upwards [cap_bound cap 0] with t ht
  have e : levelEnergy f v 0 t = (v 0 t 0)^2 := by
    unfold levelEnergy normSq
    rw [show (fun x => v 0 t x ^ 2) = (fun _ => v 0 t 0 ^ 2) from
      funext fun x => by rw [Subsingleton.elim x (0:Config 0)]]
    rw [integral_const,probReal_univ,one_smul]
  simpa only [e,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt ht.2

theorem LinearSystem.all_levels (d : LinearSystem γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (r : Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) 0) :
    ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  have z := d.unique h info mom tp sp m cap
  rintro (_|n)
  · have zero : ∀ᵐ t ∂volume.restrict (Ioc 0 T), zerothRate γ f a v t = 0 := by
      filter_upwards [(interaction_control h info mom tp).2,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp 2),
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (z 2 (by decide))] with t k i ht
      have x : normSq (f t).prob (v 2 t) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ht] with a ha
        simp [ha]
      have l := higherLevel_bound (n := 0) k (memLp_const (1:ℝ)) i
      simp only [x,mul_zero,Real.sqrt_zero,abs_nonpos_iff] at l
      rw [zerothRate,l,mul_zero]
    have j : IntervalIntegrable (zerothRate γ f a v) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le]
      exact (integrable_zero _ _ _).congr (EventuallyEq.symm zero)
    filter_upwards [r.recover tp (zeroth_integrable tp (m 0) cap) j,
      ae_restrict_mem measurableSet_Icc] with t e ht
    refine ae_of_all _ fun x => ?_
    rw [Subsingleton.elim x (0:Config 0)]
    change v 0 t 0 = 0
    rw [e,Trace.version,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2,
      integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc ht.1 le_rfl) zero),neg_zero,add_zero]
  exact z (n+1) (Nat.succ_pos _)

end KacLandau.Hierarchy.Exchange
end

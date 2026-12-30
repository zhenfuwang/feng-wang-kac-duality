import KacLandau.HierarchyEnergyForm

/-! # The energy inequality for weak equations on a strip -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t A : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

open Difference
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem level_integrable (c : Cap (times T) volume (lift f (v n)) A) :
    IntegrableOn (levelEnergy f v n) (Ioc 0 T) := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have m : AEStronglyMeasurable (levelEnergy f v n) (times T) :=
    (mass_meas c.meas).congr (ae_of_all _ (lift_mass f (v n)))
  refine Integrable.mono' (integrableOn_const (C := A^2) measure_Icc_lt_top.ne) m ?_
  filter_upwards [c.bound] with t ht
  rw [Real.norm_of_nonneg (show 0 ≤ levelEnergy f v n t from
    integral_nonneg fun _ => sq_nonneg _)]
  rw [lift_mass] at ht
  exact ht

namespace WeakStrip
variable (q : WeakStrip γ δ T f a v n V)

theorem formula : ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ w,
    testPair f v n (q.W t w) t = primitive T q.R t w := by
  filter_upwards [q.equation,ae_restrict_mem measurableSet_Ioc] with t e ht w
  have j := (show IntegrableOn q.R (Ioc δ T) volume from q.rate.integrable (by norm_num)).mono_set
    (Ioc_subset_Ioc ht.1.le le_rfl)
  have k := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm j
  rw [e w,primitive]
  exact congrArg Neg.neg k

theorem tail (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (dp : 0 ≤ δ) (dt : δ < T)
    (sp : Rows.Spatial f T v) (c : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (q : WeakStrip γ δ T f a v n V) :
    ∀ᵐ t ∂volume.restrict (Ioc δ T), levelEnergy f v n t ≤
      ∫ r in Ioc t T, budget γ f a v n r := by
  have sub := Ioc_subset_Ioc dp (le_refl T)
  obtain ⟨i,k⟩ := interaction_control h info mom (dp.trans_lt dt)
  have j (m) := ae_restrict_of_ae_restrict_of_subset (sub.trans Ioc_subset_Icc_self) (sp m)
  refine dual_tail dt ((level_integrable (c n)).mono_set sub)
    ((budget_integrable c i n).mono_set sub) (q.rate.integrable (by norm_num))
    (q.rate.integrable_norm_pow (p := 2) (by norm_num))
    (q.state.integrable_norm_pow (p := 2) (by norm_num))
    (N := fun w => normSq (f T).prob (q.W T w)) (fun w => integral_nonneg fun _ => sq_nonneg _)
    ?_ ?_ ?_
  · filter_upwards [q.tests,q.formula,j n] with t u e it w
    rw [← e w,← (u w).2]
    have d : 0 ≤ normSq (f t).prob (v n t - q.W t w) := integral_nonneg fun _ => sq_nonneg _
    rw [distance_formula it (u w).1] at d
    unfold testPair levelEnergy
    simp only [mul_comm (v n t _) (q.W t w _)]
    linarith
  · filter_upwards [q.tests,q.formula,q.repr] with t u e et
    rw [← e,← (u _).2,et]
    simp only [levelEnergy,testPair,normSq,← sq]
    ring
  filter_upwards [q.spatial,q.repr,q.diffusion,j n,j (n+2),ae_restrict_of_ae_restrict_of_subset sub k]
    with t r et d s m b
  rw [r,et,liftedRate_self]
  exact production_lower γ _ b s m d

end WeakStrip

end KacLandau.Hierarchy.Bridge
end

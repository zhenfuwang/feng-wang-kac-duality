import KacLandau.HierarchyPatchProjection
import KacLandau.HierarchyPatchPythagoras

/-! # A projected estimate with explicit spatial errors

Keep the actual level n+2 in the weak operator. Compare the adjoint
tested on the field with the diagonal weak form on its projection.
Only the negative part of this difference enters the backward bound.
All gradient integrability requirements here concern the finite sums
of localized spatial tests.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ δ T t A M : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}

def budget (γ : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  growthCost (interactionRate γ f a) (levelEnergy f v)

theorem cap_bound (b : ∀ n, Cap (times T) volume (lift f (v n)) A) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ∈ Icc 0 (A^2) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [(b n).bound] with t ht
  rw [lift_mass] at ht
  exact ⟨integral_nonneg fun _ => sq_nonneg _,ht⟩

theorem cost_integrable {Λ : ℝ → ℝ} (b : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (l : IntegrableOn Λ (Ioc 0 T)) (n : ℕ) :
    IntegrableOn (growthCost Λ (levelEnergy f v) n) (Ioc 0 T) := by
  have m (r : ℕ) : AEStronglyMeasurable (levelEnergy f v r) (volume.restrict (Ioc 0 T)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (mass_meas (b r).meas).congr (ae_of_all _ (lift_mass f (v r)))
  refine l.integrable.mul_bdd (((m n).const_mul (3*n+2)).add ((m (n+2)).const_mul (n+2)))
    (c := (3*n+2)*A^2 + (n+2)*A^2) ?_
  filter_upwards [cap_bound b n,cap_bound b (n+2)] with t x y
  change ‖(3*n+2:ℝ)*levelEnergy f v n t + (n+2)*levelEnergy f v (n+2) t‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) x.1)
    (mul_nonneg (by positivity) y.1))]
  exact add_le_add (mul_le_mul_of_nonneg_left x.2 (by positivity))
    (mul_le_mul_of_nonneg_left y.2 (by positivity))

theorem budget_integrable (b : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (l : IntegrableOn (interactionRate γ f a) (Ioc 0 T)) (n : ℕ) :
    IntegrableOn (budget γ f a v n) (Ioc 0 T) := cost_integrable b l n

namespace Frame
variable (F : Frame γ δ T f a v n m) (b : Fin m → ℝ → ℝ)

def discrepancy (t : ℝ) := (∑ i, b i t * F.Z i t) -
  (weakRate γ (f t) (a t) (F.sol b t) (v (n+2) t) (F.sol b t) -
    weightVariation (f t) (a t) (F.sol b t) (F.sol b t))

def loss (t : ℝ) := max 0 (-F.discrepancy b t)

def distanceSq (t : ℝ) := normSq (f t).prob (v n t - F.sol b t)

theorem cost_eq (h : Regular f a) (ht : t ∈ Icc δ T) :
    F.cost b t =
      2 * production γ (f t).prob (directedKernel γ (f t) (a t)) (F.sol b t)
        (v (n+2) t) (spatialGradient (F.sol b t)) + 2 * F.discrepancy b t := by
  rw [cost,F.weight_eq b h ht,← test_cancellation,discrepancy]
  ring

theorem projected_lower (h : Regular f a) (p : F.Projection b) (ht : t ∈ Icc δ T)
    (le : F.energy b t ≤ levelEnergy f v n t)
    (k : MemLp (directedKernel γ (f t) (a t)) 2 ((f t).prob.prod (f t).prob))
    (s : MemLp (v (n+2) t) 2 (law (n+2) (f t).prob))
    (g : FiniteGradient γ (f t).prob (spatialGradient (F.sol b t))) :
    -F.cost b t ≤ budget γ f a v n t + 2 * F.loss b t := by
  have r := production_lower γ _ k (F.lp b ht) s g
  rw [F.energy_eq b p ht] at le
  have d := mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 3*n+2 by positivity))
    (((n:ℝ)+2)*levelEnergy f v (n+2) t))
    (show 0 ≤ interactionRate γ f a t from Real.sqrt_nonneg _)
  rw [F.cost_eq b h ht,neg_add]
  refine add_le_add ((neg_le.mp r).trans ?_) ?_
  · exact d
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem projected_estimate (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (cap : ∀ n, Cap (times T) volume (lift f (v n)) A) (p : F.Projection b)
    (g : ∀ᵐ s ∂volume.restrict (Ioc δ T),
      FiniteGradient γ (f s).prob (spatialGradient (F.sol b s)))
    (i : IntegrableOn (F.loss b) (Ioc δ T)) :
    ∀ᵐ t ∂volume.restrict (Icc δ T), levelEnergy f v n t ≤
      (∫ r in Ioc t T, budget γ f a v n r) +
        2 * (∫ r in Ioc δ T, F.loss b r) + F.distanceSq b t := by
  have u := (h.reference mom).toRegular
  obtain ⟨l,k⟩ := interaction_control h info mom (F.positive.trans F.lt)
  have y := F.pythagoras b p sp
  filter_upwards [ae_restrict_mem measurableSet_Icc,y] with t ht et
  have sub := Ioc_subset_Ioc ht.1 (show T ≤ T from le_rfl)
  have sub' := Ioc_subset_Ioc (F.positive.le.trans ht.1) (show T ≤ T from le_rfl)
  have sub'' := sub.trans Ioc_subset_Icc_self
  obtain ⟨c,d⟩ := F.tail b u p ht
  have j := (budget_integrable cap l n).mono_set sub'
  have q := (i.mono_set sub).integrable.const_mul 2
  have r : (∫ s in Ioc t T, -F.cost b s) ≤
      ∫ s in Ioc t T, budget γ f a v n s + 2 * F.loss b s := by
    refine integral_mono_ae c.integrable.neg (j.integrable.add q) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset sub g,
      ae_restrict_of_ae_restrict_of_subset sub' k,
      ae_restrict_of_ae_restrict_of_subset (sub'.trans Ioc_subset_Icc_self) (sp (n+2)),
      ae_restrict_of_ae_restrict_of_subset sub'' y] with s hs gs ks ss es
    exact F.projected_lower b u p (sub'' hs)
      ((le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans_eq es) ks ss gs
  rw [integral_neg,← d,integral_add j.integrable q,integral_const_mul] at r
  have e := setIntegral_mono_set i (ae_of_all _ fun s => le_max_left 0 (-F.discrepancy b s))
    (ae_of_all _ fun _ hs => sub hs)
  rw [← et,add_comm]
  exact add_le_add_left (r.trans (add_le_add_right (mul_le_mul_of_nonneg_left e (by norm_num)) _)) _

end Frame
end KacLandau.Hierarchy.Bridge
end

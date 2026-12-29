import KacLandau.HierarchySliceIdentify

/-! # Weak convergence in the ambient Lebesgue space -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

variable {U : ℕ → ℝ × Config n → ℝ} {Z F : ℝ × Config n → ℝ}

theorem unlift_square (h : Regular f a) (m : Measurable Z)
    (i : MemLp Z 2 ((times T).prod volume)) : Rows.Square f T (unlift f Z) := by
  have aux : ∀ᵐ t ∂times T, MemLp (unlift f Z t) 2 (law n (f t).prob) ∧
      (∫ x, unlift f Z t x ^ 2 ∂law n (f t).prob) ≤ mass volume Z t := by
    filter_upwards [slices_l2 i] with t ht
    have eq := Real.sq_sqrt (show 0 ≤ mass volume Z t from integral_nonneg fun _ => sq_nonneg _)
    have j := unlift_slice f m t ht eq.symm.le
    rwa [eq] at j
  have r := unlift_joint h m
  refine ⟨r,?_,?_⟩
  · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact aux.mono fun _ ht => ht.1
  have j := mass_meas (lift_meas (T := T) h r)
  rw [show mass volume (lift f (unlift f Z)) = _ from funext (lift_mass f (unlift f Z))] at j
  rw [IntegrableOn,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at j
  have y : Integrable (mass volume Z) (times T) := i.integrable_sq.integral_prod_left
  exact y.mono_nonneg j (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    (aux.mono fun _ ht => ht.2)

theorem lifted_tests (h : Regular f a) (d : TestsLimit f T Φ σ v) (n : ℕ) :
    L2Limit (times T) volume (fun j => lift f (Compactness.scaled f Φ n (σ j))) (lift f (v n)) := by
  intro g i
  let G := i.aestronglyMeasurable.mk g
  have e : g =ᵐ[(times T).prod volume] G := i.aestronglyMeasurable.ae_eq_mk
  have b := unlift_square h i.aestronglyMeasurable.measurable_mk (i.ae_eq e)
  have eq (r : ℝ → Config n → ℝ) :
      (∫ t, Compactness.timePair f r (unlift f G) t ∂times T) =
        ∫ t, pairAt volume (lift f r) g t ∂times T := by
    have y : Compactness.timePair f r (unlift f G) = Compactness.timePair f (unlift f G) r :=
      funext fun _ => integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [y,unlift_pair]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod e] with t ht
    exact integral_congr_ae (ht.mono fun x hx => by dsimp only; rw [hx,mul_comm])
  have k := d n _ (b.mixed h)
  rw [← eq]
  exact k.congr (fun _ => eq _)


end KacLandau.Hierarchy.Bridge
end

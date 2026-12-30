import KacLandau.HierarchyPhysicalCharge
import KacLandau.HierarchyPhysicalView

/-! # From the measurability of the exchange charge to the weak measurability of the source -/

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


open Rows
theorem transfer {g : ℝ → ℝ} (h : Measurable (fun t : Ioi (0:ℝ) => g t)) :
    AEStronglyMeasurable g (times T) := by
  unfold times
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine (h.comp posTime_meas).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.comp_apply,posTime_eq ht.1]

def ChargeMeas (γ T : ℝ) (f : Curve) (n : ℕ) :=
  ∀ (u w : ℝ → Config (n+1) → ℝ), Joint u → Joint w →
    (∀ᵐ t ∂times T, MemLp (u t) 2 (law (n+1) (f t).prob)) →
    (∀ᵐ t ∂times T, MemLp (w t) 2 (law (n+1) (f t).prob)) →
    AEStronglyMeasurable (fun t => bilinear γ (f t) (u t) (w t)) (times T)

theorem source_time (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r)) (cm : ChargeMeas γ T f n)
    (g : Bridge.Space (n+1)) :
    AEStronglyMeasurable (fun t => functional γ f a v n t (pull f g t)) (times T) := by
  have y := (h.reference mom).toRegular
  have z : Joint (pull f g) := unlift_joint y ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  let u (t : ℝ) := v (n+1) t ∘ place (Fin.last n)
  let w (i : Fin (n+1)) (t : ℝ) := pull f g t ∘ place i
  have mp (i : Fin (n+1)) := (place_mp (f 0) i).measurable
  have a' : Joint u := joint_comp (m _) (mp _)
  have b' (i) : Joint (w i) := joint_comp z (mp i)
  have j : Joint (fun t => first (f t) (a t)) :=
    joint_comp (joint_score y) measurable_fst
  have b (i) : AEStronglyMeasurable (fun t => single γ (f t) (a t) (u t) (w i t)) (times T) := by
    have q := cm u (w i) a' (b' i)
      ((sp _).mono fun t ht => ht.comp_measurePreserving (place_mp (f t) _))
      (ae_of_all _ fun t => (pull_lp f g t).comp_measurePreserving (place_mp (f t) _))
    exact (q.add (transfer (g := fun t => samePair (f t).prob (first (f t) (a t)) (u t) (w i t))
      (same_joint y j a' (b' i)))).sub (transfer
        (g := fun t => samePair (f t).prob (directedRatio γ (f t)) (u t) (w i t))
        (same_joint y (joint_ratio_first y _) a' (b' i)))
  have c := joint_comp (m _) (lastTwo_mp (f 0) (n+1)).measurable
  have d := transfer (T := T) (g := fun t => higherLevel (f t).prob
    (directedKernel γ (f t) (a t)) (pull f g t) (v (n+1+2) t ∘ lastTwo (n+1)))
    (higher_meas h mom z c)
  exact (Finset.aemeasurable_fun_sum _ (fun i _ => (b i).aemeasurable)).aestronglyMeasurable.add
    (d.const_mul _)

end Physical

end KacLandau.Hierarchy.Exchange
end

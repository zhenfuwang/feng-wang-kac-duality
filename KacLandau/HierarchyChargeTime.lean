import KacLandau.HierarchyChargeEnergy

/-! # Measurability and right time averages of the clipped energy -/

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

theorem mass_time (h : Regular f a) (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) (n k : ℕ) :
    IntegrableOn (fun t => 2 * mass k (f t) (v n t)) (Ioc 0 T) := by
  have c := (cutoff_smooth (n := n) k).continuous.measurable
  have y := (truncation k).continuous.measurable
  have p := Rows.joint_tensor h n
  have r := m n
  unfold Rows.Joint at p r
  have j := (p.mul ((c.comp measurable_snd).mul (y.comp r))).stronglyMeasurable
  have d : AEStronglyMeasurable (fun t => mass k (f t) (v n t)) (volume.restrict (Ioc 0 T)) := by
    refine (j.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [mass,← PDF.prob_tensor,PDF.expect,Pi.mul_apply,Function.comp_apply,posTime_eq ht.1]
    rfl
  have u : IntegrableOn (fun _ => A^2) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  refine (u.integrable.mono_nonneg d ?_ ?_).const_mul _
  · exact ae_of_all _ fun _ => integral_nonneg fun _ =>
      mul_nonneg (shellCut_nn _ _) (energy_nn _ _)
  filter_upwards [cap_bound cap n,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp n)]
    with t ht it
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (shellCut_nn _ _) (energy_nn _ _)) it.integrable_sq ?_).trans ht.2
  filter_upwards with x
  exact (mul_le_of_le_one_left (energy_nn _ _) (shellCut_le _ _)).trans
    (div_le_self (sq_nonneg _) (by linarith [den_ge k (v n t x)]))

theorem Patch.average (p : Patch γ T f a v n k s b)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (hs : 0 < s) (sb : s < b) (bt : b ≤ T)
    (i : IntegrableOn (fun t => 2 * mass k (f t) (v (n+1) t)) (Ioc 0 T)) :
    let R := fun t => ramp s b t * (2 * remainder γ k n f a v t)
    IntegrableOn R (Ioc 0 T) ∧
    (∫ t in Ioc s b, 2 * mass k (f t) (v (n+1) t)) ≤ ∫ t in Ioc (0:ℝ) T, R t := by
  obtain ⟨j,z⟩ := p.truncated sp m sb
  have l := i.integrable.indicator (measurableSet_Ioc (a := s) (b := b))
  let R := fun t => ramp s b t * (2 * remainder γ k n f a v t)
  have y : Integrable R (volume.restrict (Ioc 0 T)) := by
    refine ((j.integrable.const_mul 2).add l).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply,window,R,indicator]
    split <;> ring
  refine ⟨y,?_⟩
  have q := integral_add (j.integrable.const_mul 2) l
  rw [integral_const_mul,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hs.le bt)] at q
  refine le_trans (le_add_of_nonneg_left (mul_nonneg zero_le_two z)) (q.symm.le.trans_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [window,indicator]
    split <;> ring)

end KacLandau.Hierarchy.Exchange
end

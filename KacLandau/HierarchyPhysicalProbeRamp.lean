import KacLandau.HierarchyChargeLocal

/-! # The ramp test in time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

theorem ramp_lip (s b : ℝ) : LipschitzWith 1 (ramp s b) := by
  have h : LipschitzWith 1 (fun t : ℝ => t-s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  simpa only [max_eq_right (show (0 : ℝ≥0) ≤ 1 from zero_le_one)] using!
    (LipschitzWith.const (b-s)).min ((LipschitzWith.const (0:ℝ)).max h)

theorem ramp_bounds (sb : s < b) (t : ℝ) : ramp s b t ∈ Icc 0 (b-s) :=
  ⟨le_min (sub_nonneg.mpr sb.le) (le_max_left _ _),min_le_left _ _⟩

theorem window_bounds (s b t : ℝ) : window s b t ∈ Icc 0 1 := by
  by_cases h : t ∈ Ioc s b <;> simp [window,h]

theorem ramp_zero (sb : s < b) (ht : t ≤ s) : ramp s b t = 0 := by
  rw [ramp,max_eq_left (sub_nonpos.mpr ht),min_eq_right (sub_nonneg.mpr sb.le)]

theorem window_zero (ht : t ≤ s) : window s b t = 0 :=
  indicator_of_notMem (fun h => ht.not_gt h.1) _

theorem ramp_deriv (sb : s < b) (ha : t ≠ s) (hb : t ≠ b) :
    HasDerivAt (ramp s b) (window s b t) t := by
  rcases ha.lt_or_gt with h|h
  · rw [window_zero h.le]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq
      (Eventually.mono (gt_mem_nhds h) fun r hr => ramp_zero sb (le_of_lt hr))
  rcases hb.lt_or_gt with y|y
  · rw [window,indicator_of_mem (show t ∈ Ioc s b from ⟨h,y.le⟩)]
    refine ((hasDerivAt_id' t).sub_const s).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h,gt_mem_nhds y] with r hr yr
    rw [ramp,max_eq_right (sub_nonneg.mpr (le_of_lt hr)),
      min_eq_right (sub_le_sub (le_of_lt yr) (le_refl s))]
  rw [window,indicator_of_notMem (show t ∉ Ioc s b from fun r => y.not_ge r.2)]
  refine (hasDerivAt_const t (b-s)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds y] with r hr
  rw [ramp,min_eq_left ((sub_le_sub (le_of_lt hr) (le_refl s)).trans (le_max_right _ _))]

theorem time_derivative (h : Regular f a) (sb : s < b) (k : ℕ) (x : Config n) :
    ∀ᵐ t ∂times T, HasDerivAt (fun r => densityTest f k s b (r,x))
      (densityTime f a k s b (t,x)) t := by
  have e (r : ℝ) : ∀ᵐ t ∂times T, t ≠ r :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [e 0,e s,e b,ae_restrict_mem measurableSet_Icc] with t d u v ht
  have p : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm d)
  have y : HasDerivAt (fun r => (f r).tensor n x) (tensorDot n (f t).val (a t) x) t :=
    hasDeriv_tensor (h.deriv t p) n x
  exact ((ramp_deriv sb u v).mul_const (cutoff k x)).mul y

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

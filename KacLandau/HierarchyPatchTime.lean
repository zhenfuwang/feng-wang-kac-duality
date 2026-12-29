import KacLandau.HierarchyPatch

/-! # Weak terminal values from local ramp tests

Time-integrated convergence cannot determine the value assigned at a
single time. The finite identity determines the absolutely continuous
version on a final interval, and also the limit of the terminal averages
of the original pairing.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Trace Compactness

variable {δ T M : ℝ} {y z : ℝ → ℝ} {n : ℕ} {v : Levels}
  {f : Curve} {a : ScalarField} {g : Factors n}

theorem patch_pair_integrable (h : Regular f a) (b : bounded f T v)
    (hs : δ ∈ Ioo 0 T) (d : ∀ t ∈ Ioc δ T, ∀ x, product g x ≤ M * (f t).tensor n x) :
    IntervalIntegrable (productPair v g) volume δ T := by
  obtain ⟨_,l⟩ := b n
  have i := (pairing l ((ratio_square h g d).mixed h)).1
  rw [← lift_pair] at i
  have sub : Ioc δ T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
  refine (IntegrableOn.mono_set i sub).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Compactness.timePair,productPair,← PDF.prob_tensor,PDF.expect,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ratioTest,ht,↓reduceIte]
  rcases (((f t).tensor n).nonneg x).eq_or_lt with e|e
  · have r := d t ht x
    rw [← e,mul_zero] at r
    rw [← e,le_antisymm r ((product g).nonneg _),zero_mul,zero_mul]
  field_simp

def LocalRamps (δ T : ℝ) (y z : ℝ → ℝ) :=
  ∀ s ∈ Ioo δ T, (∫ t in s..T, y t) = (T-s)*0 - ∫ t in s..T, (t-s)*z t

theorem LocalRamps.recover (e : LocalRamps δ T y z) (dp : 0 < δ) (dt : δ < T)
    (i : IntervalIntegrable y volume δ T) (h : IntervalIntegrable z volume 0 T) :
    y =ᵐ[volume.restrict (Icc δ T)] version T 0 z := by
  have c := (version_ac 0 h).continuousOn
  rw [uIcc_of_le (dp.trans dt).le] at c
  have j : IntervalIntegrable (version T 0 z) volume δ T := (c.mono (Icc_subset_Icc_left dp.le)).intervalIntegrable_of_Icc dt.le
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc,EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [i.ae_hasDerivAt_integral,j.ae_hasDerivAt_integral] with t ht dt' u
  have it : t ∈ uIcc δ T := by rw [uIcc_of_le dt.le]; exact Ioo_subset_Icc_self u
  apply (ht it T (by simp)).unique
  refine (dt' it T (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds u.1 u.2] with s hs
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm s T (f := version T 0 z),
    e s hs,version_ramps 0 h s ⟨dp.trans hs.1,hs.2⟩]

theorem LocalRamps.averages (e : LocalRamps δ T y z) (dp : 0 < δ) (dt : δ < T)
    (h : IntervalIntegrable z volume 0 T) :
    Tendsto (fun s => (∫ t in s..T, y t) / (T-s)) (𝓝[<] T) (𝓝 0) := by
  have c := (version_ac 0 h).continuousOn
  rw [uIcc_of_le (dp.trans dt).le] at c
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨r,rp,b⟩ := Metric.continuousWithinAt_iff.mp
    (c T (right_mem_Icc.mpr (dp.trans dt).le)) (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (max_lt dt (show T-r < T by linarith)))] with s st lb
  have ts : s < T := st
  have ds : δ < s := (le_max_left _ _).trans_lt lb
  have rs : T-r < s := (le_max_right _ _).trans_lt lb
  rw [dist_zero_right,e s ⟨ds,ts⟩,← version_ramps 0 h s ⟨dp.trans ds,ts⟩,
    norm_div,Real.norm_of_nonneg (sub_pos.mpr ts).le]
  refine lt_of_le_of_lt ((div_le_iff₀ (sub_pos.mpr ts)).mpr ?_) (half_lt_self he)
  rw [← abs_of_pos (sub_pos.mpr ts)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le ts.le] at ht
  have k := b (show t ∈ Icc 0 T from ⟨(dp.trans (ds.trans ht.1)).le,ht.2⟩)
    (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1])
  rw [version_end,dist_zero_right] at k
  exact k.le

end KacLandau.Hierarchy.Bridge
end

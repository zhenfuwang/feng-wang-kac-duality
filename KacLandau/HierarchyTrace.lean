import KacLandau.HierarchyDistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Recovering time traces from integrated tests

For a spatial test fixed throughout, use the ramp t ↦ t-s on [s,T].
Its terminal value is T-s. These tests recover every tail integral of
the limit pairing and hence determine its absolutely continuous version.
The version, and in particular its endpoint, are constructed here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {T b s : ℝ} {y z : ℝ → ℝ}

/-- Integrated identity with a free terminal value of the test. -/
def Ramps (T : ℝ) (y z : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, (∫ t in s..T, y t) =
    (T-s)*b - ∫ t in s..T, (t-s)*z t

def version (T b : ℝ) (z : ℝ → ℝ) (t : ℝ) := b + ∫ r in T..t, z r

@[simp] theorem version_end : version T b z T = b := by simp [version]

theorem version_ac (b : ℝ) (h : IntervalIntegrable z volume 0 T) :
    AbsolutelyContinuousOnInterval (version T b z) 0 T :=
  (contDiffOn_const (c := b)).absolutelyContinuousOnInterval.add
    (h.absolutelyContinuousOnInterval_intervalIntegral (by simp))

theorem version_deriv (b : ℝ) (h : IntervalIntegrable z volume 0 T) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 T → HasDerivAt (version T b z) (z t) t := by
  filter_upwards [h.ae_hasDerivAt_integral] with t ht it
  exact (ht it T (by simp)).const_add _

theorem version_ramps (b : ℝ) (h : IntervalIntegrable z volume 0 T) :
    Ramps T (version T b z) z b := by
  intro s hs
  have sub : uIcc s T ⊆ uIcc 0 T := uIcc_subset_uIcc
    (by rw [uIcc_of_le (hs.1.trans hs.2).le]; exact Ioo_subset_Icc_self hs) (by simp)
  have a : AbsolutelyContinuousOnInterval (fun t => t-s) s T :=
    (contDiffOn_id.sub contDiffOn_const).absolutelyContinuousOnInterval
  have e := a.integral_mul_deriv_eq_deriv_mul ((version_ac b h).mono sub)
  have d : deriv (fun t => t-s) = fun _ => 1 :=
    funext fun t => ((hasDerivAt_id' t).sub_const s).deriv
  have i : (∫ t in s..T, (t-s) * deriv (version T b z) t) =
      ∫ t in s..T, (t-s) * z t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [version_deriv b h] with t ht u
    rw [(ht (sub (uIoc_subset_uIcc u))).deriv]
  simp only [version_end,sub_self,zero_mul,sub_zero,d,one_mul,i] at e
  linarith only [e]

theorem Ramps.recover (e : Ramps T y z b) (p : 0 < T)
    (i : IntervalIntegrable y volume 0 T) (h : IntervalIntegrable z volume 0 T) :
    y =ᵐ[volume.restrict (Icc 0 T)] version T b z := by
  have j : IntervalIntegrable (version T b z) volume 0 T := (version_ac b h).continuousOn.intervalIntegrable
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc,EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [i.ae_hasDerivAt_integral,j.ae_hasDerivAt_integral] with t ht dt u
  have it : t ∈ uIcc 0 T := by rw [uIcc_of_le p.le]; exact Ioo_subset_Icc_self u
  apply (ht it T (by simp)).unique
  refine (dt it T (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds u.1 u.2] with s hs
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm s T (f := version T b z),
    e s hs,version_ramps b h s hs]

/-- A continuous pairing has only one representative. Its endpoint is
therefore forced, even though weak convergence ignored null time sets. -/
theorem Ramps.pointwise (e : Ramps T y z b) (p : 0 < T)
    (c : ContinuousOn y (Icc 0 T)) (h : IntervalIntegrable z volume 0 T) :
    EqOn y (version T b z) (Icc 0 T) := by
  have k := (version_ac b h).continuousOn
  rw [uIcc_of_le p.le] at k
  exact Measure.eqOn_of_ae_eq
    (e.recover p (c.intervalIntegrable_of_Icc p.le) h) c k
    (by rw [interior_Icc,closure_Ioo p.ne])

/-- Integration by parts on an interval meeting T. Only interior
derivatives are used. -/
theorem ramp_finite (hs : s < T) (c : ContinuousOn y (Icc s T))
    (d : ∀ t ∈ Ioo s T, HasDerivAt y (z t) t)
    (i : IntervalIntegrable z volume s T) :
    (∫ t in s..T, y t) = (T-s)*y T - ∫ t in s..T, (t-s)*z t := by
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t => t-s) (u' := fun _ => 1) (continuous_id.sub continuous_const).continuousOn
    (by rw [uIcc_of_le hs.le]; exact c)
    (fun t _ => (hasDerivAt_id' t).sub_const s)
    (by rw [min_eq_left hs.le,max_eq_right hs.le]; exact d)
    intervalIntegrable_const i
  simp only [sub_self,zero_mul,sub_zero,one_mul] at e
  linarith only [e]

end KacLandau.Hierarchy.Trace
end

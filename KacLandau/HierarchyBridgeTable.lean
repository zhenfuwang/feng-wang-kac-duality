import KacLandau.HierarchyBridgeRows

/-!
# Mixed tests with a ramp weight

The ramp acts on the test fields before taking the weak limit. Spatial
pairings may be given directly on the active variables, or through
conditional projection of a field on an ambient configuration.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Scaling

variable {R n N : ℕ} {s T B : ℝ} {f : Curve} {v : Levels}
    {G : Rows.Fields R} {Φ : Family}

def rampWeight (s T : ℝ) := (Ioc s T).indicator (fun t => t-s)

def rampFields (s T : ℝ) (G : Rows.Fields R) : Rows.Fields R :=
  fun k u t x => rampWeight s T t * G k u t x

theorem ramp_admissible (hs : s ∈ Ioo 0 T) (g : Rows.Admissible f T G) :
    Rows.Admissible f T (rampFields s T G) := by
  intro k u
  let F := lift f (G k u)
  let w := rampWeight s T
  have m : Measurable w := (measurable_id.sub measurable_const).indicator measurableSet_Ioc
  have l : lift f (rampFields s T G k u) = fun z => w z.1 * F z := by
    funext z
    simp only [lift,rampFields,F,w]
    ring
  rw [l]
  have i := g k u
  refine ⟨(m.comp measurable_fst).aestronglyMeasurable.mul i.meas,?_,?_⟩
  · filter_upwards [i.slices] with t ht using ht.const_mul _
  have e : (fun t => √(mass volume (fun z => w z.1 * F z) t)) =
      fun t => |w t| * √(mass volume F t) := by
    funext t
    simp only [mass,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  rw [e]
  refine i.norm.bdd_mul (continuous_abs.measurable.comp m).aestronglyMeasurable (c := T) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  by_cases a : t ∈ Ioc s T
  · simp only [w,rampWeight,indicator_of_mem a,abs_of_pos (sub_pos.mpr a.1)]
    linarith [hs.1,a.2]
  simpa [w,rampWeight,a] using (hs.1.trans hs.2).le

def slice (f : Curve) (G : Rows.Fields R) (v : Levels) (t : ℝ) : Rows.Data R :=
  fun k u => Compactness.timePair f (v u.card) (G k u) t

def bounded (f : Curve) (T : ℝ) (v : Levels) :=
  ∀ n, ∃ C : ℝ, Cap (Trace.period T) volume (lift f (v n)) C

theorem entry_int (b : bounded f T v) (g : Rows.Admissible f T G) (k u) :
    IntegrableOn (fun t => slice f G v t k u) (Icc 0 T) := by
  obtain ⟨_,j⟩ := b u.card
  simp only [slice,lift_pair]
  exact (pairing j (g k u)).1

theorem entry (hs : s ∈ Ioo 0 T) (b : bounded f T v)
    (g : Rows.Admissible f T G) (k u) :
    Computes s T (fun t => slice f G v t k u) (Rows.table f T (rampFields s T G) v k u) := by
  have sub : Ioc s T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
    ((entry_int b g _ _).mono_set sub),?_⟩
  rw [intervalIntegral.integral_of_le hs.2.le,← Set.inter_eq_left.mpr sub,
    ← Measure.restrict_restrict measurableSet_Ioc,← integral_indicator measurableSet_Ioc,Rows.table]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases e : t ∈ Ioc s T
  · simp only [indicator_of_mem e,slice,Compactness.timePair,rampFields,rampWeight,
      mul_left_comm _ (t-s),integral_const_mul]
  simp [Compactness.timePair,rampFields,rampWeight,e]

theorem bounded_unscaled
    (cap : ∀ m, Cap (Trace.period T) volume (lift f (Compactness.scaled f Φ m N)) B) :
    bounded f T (Rows.unscaled f Φ N) := by
  intro m
  by_cases h : m ≤ N
  · let w := Scaling.weight N m
    have w' : w ≠ 0 := (weight_pos h).ne'
    have e : lift f (Rows.unscaled f Φ N m) =
        fun z => w⁻¹ * lift f (Compactness.scaled f Φ m N) z := by
      funext z
      simp only [lift,Compactness.scaled,Rows.unscaled]
      change _ = w⁻¹ * (_ * (w * _))
      rw [mul_left_comm w⁻¹,← mul_assoc w⁻¹,inv_mul_cancel₀ w',one_mul]
    refine ⟨w⁻¹ * B,?_⟩
    rw [e]
    refine ⟨(cap m).meas.const_mul _,?_,?_⟩
    · filter_upwards [(cap m).slices] with t ht using ht.const_mul _
    filter_upwards [(cap m).bound] with t ht
    simp only [mass,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  have e : lift f (Rows.unscaled f Φ N m) = 0 := by
    funext z
    simp [Rows.unscaled,lift,projected,h]
  rw [e]
  exact ⟨0,aestronglyMeasurable_zero,ae_of_all _ fun _ => MemLp.zero,
    ae_of_all _ fun t => by simp [mass]⟩

end KacLandau.Hierarchy.Bridge
end

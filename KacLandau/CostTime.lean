import KacLandau.CostLimit

/-! # Space-time measurability for the regularized collision costs -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau

/-- Use the time 1 outside the positive half-line when taking a measurable extension. -/
def posTime (s : ℝ) : Ioi (0:ℝ) :=
  ⟨if 0 < s then s else 1,by split <;> simp_all⟩

@[fun_prop] theorem posTime_meas : Measurable posTime :=
  (Measurable.ite (p := fun t => 0 < t) measurableSet_Ioi measurable_id
    (measurable_const (a := (1:ℝ)))).subtype_mk

theorem posTime_eq {s : ℝ} (h : 0 < s) : (posTime s : ℝ) = s := by simp [posTime,h]

variable {γ T : ℝ} {f : Curve} {a : ScalarField}

theorem positive_meas {X : Type*} [MeasurableSpace X] {u : ℝ → X → ℝ}
    (c : ∀ t, 0 < t → ∀ z, ContinuousAt (fun s => u s z) t)
    (m : ∀ t, 0 < t → Measurable (u t)) (T : ℝ) (ν : Measure X) [SFinite ν] :
    AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioc 0 T)).prod ν) := by
  have d (z : X) : Continuous (fun t : Ioi (0:ℝ) => u t z) :=
    continuous_iff_continuousAt.mpr fun t =>
      (c t t.property z).comp continuous_subtype_val.continuousAt
  have b := measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Ioi (0:ℝ) => u t) d (fun t => m t t.property)
  have k : Measurable (fun z : ℝ × X => u (posTime z.1) z.2) :=
    b.comp ((posTime_meas.comp measurable_fst).prodMk measurable_snd)
  apply k.aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := T)))] with z hz
  rw [posTime_eq hz.1]
  rfl

namespace Regular

variable (h : Regular f a) (b : Offset) (γ : ℝ)
include h

theorem time_cost (t : ℝ) (r : 0 < t) (z : Velocity × Velocity) :
    ContinuousAt (fun s => b.approxCost γ (f s) z) t := by
  have d (i : Axis) (x : Velocity) := (h.time_p b i).time t r x
  have e (i j : Axis) (x : Velocity) := (h.time_H b i j).time t r x
  have l (x : Velocity) := h.rap.time t r x
  unfold Offset.approxCost Offset.quotient pairOp contract dot Offset.relativeH Offset.gap
  fun_prop

theorem cost_space_time (T : ℝ) :
    AEStronglyMeasurable (fun z : ℝ × (Velocity × Velocity) => b.approxCost γ (f z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  positive_meas (u := fun s => b.approxCost γ (f s)) (h.time_cost b γ)
    (fun _ p => b.approx_meas γ (h.profile p)) T volume

end Regular
end KacLandau
end

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import KacLandau.SDEJointObserved

/-! # Independence of the entire auxiliary Wiener past and future increments -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

namespace Noise
variable {n : ℕ} {s t : ℝ≥0}

abbrev Aux (n : ℕ) := Samples n Wiener.Path
abbrev Observations (n : ℕ) := Channel n × ℝ≥0

def elapsed (s : ℝ≥0) (i : Observations n) := driver Wiener.version i.1 (min i.2 s)

def remaining (s : ℝ≥0) (i : Observations n) := driver Wiener.version i.1 i.2 - elapsed s i

abbrev past (n : ℕ) (s : ℝ≥0) : MeasurableSpace (Aux n) :=
  MeasurableSpace.comap (fun w i => elapsed s i w) inferInstance

abbrev future (n : ℕ) (s : ℝ≥0) : MeasurableSpace (Aux n) :=
  MeasurableSpace.comap (fun w i => remaining s i w) inferInstance

theorem at_meas (c : Channel n) (t : ℝ≥0) : Measurable (driver Wiener.version c t) :=
  (Wiener.measurable_version t).comp (measurable_pi_apply c)

theorem past_le (s : ℝ≥0) : past n s ≤ inferInstanceAs (MeasurableSpace (Aux n)) :=
  by
    rw [past,← measurable_iff_comap_le]
    exact Measurable.of_eval fun i => at_meas i.1 (min i.2 s)

theorem future_le (s : ℝ≥0) : future n s ≤ inferInstanceAs (MeasurableSpace (Aux n)) :=
  by
    rw [future,← measurable_iff_comap_le]
    exact Measurable.of_eval fun i => (at_meas i.1 i.2).sub (at_meas i.1 (min i.2 s))

theorem elapsed_meas (s : ℝ≥0) (i : Observations n) : Measurable[past n s] (elapsed s i) :=
  (measurable_pi_apply i).comp
    (show Measurable[past n s] (fun w j => elapsed s j w) from Measurable.of_comap_le le_rfl)

theorem remaining_meas (s : ℝ≥0) (i : Observations n) :
    Measurable[future n s] (remaining s i) :=
  (measurable_pi_apply i).comp
    (show Measurable[future n s] (fun w j => remaining s j w) from Measurable.of_comap_le le_rfl)

theorem past_mono (l : s ≤ t) : past n s ≤ past n t := by
  rw [past,← measurable_iff_comap_le]
  let _ : MeasurableSpace (Aux n) := past n t
  refine Measurable.of_eval fun i => ?_
  simpa only [elapsed,min_assoc,min_eq_left l] using elapsed_meas t (i.1,min i.2 s)

theorem split_gaussian (s : ℝ≥0) :
    IsGaussianProcess (Sum.elim (elapsed s) (remaining s)) (ν n) := by
  classical
  constructor
  intro I
  let obs : ↥I → Observations n := fun j => Sum.elim id id j.val
  let S := I.attach.image (fun j => (obs j).2) ∪ I.attach.image (fun j => min (obs j).2 s)
  let ev (c : Channel n) (i : ↥S) : (Channel n → ↥S → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).comp (ContinuousLinearMap.proj c)
  let A (j : ↥I) := ev (obs j).1 ⟨(obs j).2,Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨j,Finset.mem_attach _ j,rfl⟩)⟩
  let B (j : ↥I) := ev (obs j).1 ⟨min (obs j).2 s,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨j,Finset.mem_attach _ j,rfl⟩)⟩
  let L := ContinuousLinearMap.pi fun j : ↥I => if j.val.isLeft then B j else A j - B j
  refine ((joint_gaussian S n).map L).congr (Eventually.of_forall fun w => ?_)
  funext j
  rcases j with ⟨i|i,h⟩ <;> rfl

theorem split (n : ℕ) (s : ℝ≥0) : Indep (past n s) (future n s) (ν n) := by
  refine (split_gaussian (n := n) s).indepFun_of_covariance_eq_zero
    (fun i => (at_meas _ _).aemeasurable)
    (fun j => ((at_meas _ _).sub (at_meas _ _)).aemeasurable) (fun i j => ?_)
  have m (c : Channel n) (t) := ((driver_brownian Wiener.brownian c).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have z (c : Channel n) (t) := (driver_brownian Wiener.brownian c).integral_eval t
  unfold remaining elapsed
  rw [covariance_sub_right (m _ _) (m _ _) (m _ _)]
  simp only [covariance,z,sub_zero,Pulse.brownian_covariance,NNReal.coe_min]
  rw [← min_assoc,min_eq_left (show min (min (i.2:ℝ) s) j.2 ≤ s from
    (min_le_left _ _).trans (min_le_right _ _)),sub_self]

end Noise

end Terminal
end KacLandau.SDE.Driver
end

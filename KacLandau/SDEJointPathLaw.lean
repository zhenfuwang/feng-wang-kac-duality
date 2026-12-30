import KacLandau.SDEJointShift

/-! # The signed future array as a measurable function of the shifted upper triangle -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

abbrev MatrixPath (n : ℕ) := ℝ≥0 → Fin n → Fin n → Velocity

def signedPath (x : ℝ≥0 → Channel n → ℝ) (t : ℝ≥0) (i j : Fin n) : Velocity :=
  WithLp.toLp 2 (fun a => oriented (fun k l b =>
    if h : (k,l) ∈ edges n then x t (⟨(k,l),h⟩,b) else 0) i j a)

theorem signed_meas (n : ℕ) : Measurable (signedPath (n := n)) := by
  refine Measurable.of_eval fun t => Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
  simp only [oriented]
  split_ifs <;> fun_prop

theorem signed_diff (x : ℝ≥0 → Channel n → ℝ) (u t : ℝ≥0) (i j : Fin n) :
    signedPath (fun s c => x (u+s) c - x u c) t i j =
    signedPath x (u+t) i j - signedPath x u i j := by
  ext a
  simp only [signedPath,PiLp.sub_apply,WithLp.ofLp_toLp,oriented]
  split_ifs <;> ring

def futureArray (Z : Fin n → Fin n → ℝ≥0 → Ω → Velocity) (u : ℝ≥0) (q : Ω) :
    MatrixPath n := fun t i j => Z i j (u+t) q - Z i j u q

def wholeArray (Z : Fin n → Fin n → ℝ≥0 → Ω → Velocity) (q : Ω) :
    MatrixPath n := fun t i j => Z i j t q

theorem signed_future (a : IncrementsLaw Y F μ) (u : ℝ≥0) :
    μ.map (signedPath ∘ view (shifted Y u)) = μ.map (signedPath ∘ view Y) ∧
    Indep (F u) (MeasurableSpace.comap (signedPath ∘ view (shifted Y u)) inferInstance) μ := by
  obtain ⟨e,d⟩ := a.future_path u
  constructor
  · rw [← Measure.map_map (signed_meas n) (a.shift_law u).view_meas,
      ← Measure.map_map (signed_meas n) a.view_meas,e]
  · refine indep_of_indep_of_le_right d ?_
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (signed_meas n).comap_le

end ArrayLaw

namespace WienerIntegral
open ArrayLaw

variable {n : ℕ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}

theorem array_future (a : IncrementsLaw Y (joint X m μ) (source n μ)) (u : ℝ≥0) :
    (source n μ).map (futureArray (pairArray Y) u) = (source n μ).map (wholeArray (pairArray Y)) ∧
    Indep (joint X m μ u)
      (MeasurableSpace.comap (futureArray (pairArray Y) u) inferInstance) (source n μ) := by
  have h : futureArray (pairArray Y) u = signedPath ∘ view (shifted Y u) := by
    funext q t i j
    exact (signed_diff (view Y q) u t i j).symm
  rw [h]
  exact signed_future a u

end WienerIntegral
end KacLandau.SDE.Driver
end

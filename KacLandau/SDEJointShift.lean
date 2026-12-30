import KacLandau.SDEMeshInitial
import KacLandau.SDEJointEdges

/-! # Independence of the entire future driving path from the joint past -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

def shifted (Y : Channel n → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (c : Channel n)
    (t : ℝ≥0) (q : Ω) := Y c (u+t) q - Y c u q

def shiftedPast (F : Filtration ℝ≥0 mΩ) (u : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  ⟨fun t => F (u+t),fun _ _ l => F.mono (add_le_add_right l u),fun _ => F.le _⟩

namespace IncrementsLaw
variable (a : IncrementsLaw Y F μ)
include a

omit [IsProbabilityMeasure μ] in
theorem shift_law (u : ℝ≥0) : IncrementsLaw (shifted Y u) (shiftedPast F u) μ := by
  have e (s t) : delta (shifted Y u) s t = delta Y (u+s) (u+t) := by
    funext q c
    simp only [delta,shifted,sub_sub_sub_cancel_right]
  refine ⟨fun c t => (a.adapted c (u+t)).sub
      ((a.adapted c u).mono (F.mono (le_self_add))),fun c => ?_,fun s t l => ?_,fun s t l => ?_⟩
  · exact Eventually.of_forall fun q => by simp [shifted]
  · rw [e]
    have h := a.law (u+s) (u+t) (add_le_add_right l u)
    have k : u+t-(u+s) = t-s := by
      ext
      rw [NNReal.coe_sub (add_le_add_right l u),NNReal.coe_sub l,NNReal.coe_add,NNReal.coe_add]
      ring
    rwa [k] at h
  · rw [e]
    exact a.indep _ _ (add_le_add_right l u)

/-- The whole shifted process has the same path law as the original one and is
independent of everything known at the shift time, for every deterministic shift. -/
theorem future_path (u : ℝ≥0) :
    μ.map (view (shifted Y u)) = μ.map (view Y) ∧
    Indep (F u) (MeasurableSpace.comap (view (shifted Y u)) inferInstance) μ := by
  have h := a.shift_law u
  refine ⟨h.law_eq a,?_⟩
  have r := h.initial_indep
  change Indep (F (u+0)) _ μ at r
  rwa [add_zero] at r

end IncrementsLaw

end ArrayLaw
end KacLandau.SDE.Driver
end

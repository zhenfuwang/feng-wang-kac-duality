import KacLandau.SDEJointIdentification

/-! # Grouping independent Cartesian paths by undirected edges -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

/-- For a finite grid of coordinates, grouping all coordinates with the same first
index preserves independence between groups. This applies to entire trajectories. -/
theorem grouped {I J E : Type*} [Fintype I] [Fintype J] [MeasurableSpace E]
    {Z : I × J → Ω → E} (m : ∀ k, Measurable (Z k)) (h : iIndepFun Z μ) :
    iIndepFun (fun i q j => Z (i,j) q) μ := by
  let f (i : I) (q : Ω) (j : J) := Z (i,j) q
  have a (i : I) : Measurable (f i) := Measurable.of_eval fun j => m (i,j)
  let L (i : I) := μ.map (f i)
  let R (k : I × J) := μ.map (Z k)
  have p (k) : IsProbabilityMeasure (R k) :=
    (Measure.isProbabilityMeasure_map_iff (m k).aemeasurable).mpr inferInstance
  have d (i) : IsProbabilityMeasure (L i) :=
    (Measure.isProbabilityMeasure_map_iff (a i).aemeasurable).mpr inferInstance
  have r (i : I) : L i = Measure.pi (fun j => R (i,j)) := by
    have g := h.precomp (show Function.Injective (fun j : J => (i,j)) from
      fun _ _ l => congrArg Prod.snd l)
    exact g.map_fun_eq_pi_map fun j => (m _).aemeasurable
  let e := MeasurableEquiv.curry I J E
  have u : Measure.pi R = (Measure.pi L).map e.symm := by
    apply Measure.pi_eq
    intro C b
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi b)]
    have v : e.symm ⁻¹' (Set.univ.pi C) =
        Set.univ.pi (fun i => Set.univ.pi (fun j => C (i,j))) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      exact ⟨fun a i j => a (i,j),fun a k => a k.1 k.2⟩
    rw [v,Measure.pi_pi,Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [r,Measure.pi_pi]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (a i).aemeasurable)).mpr
  change μ.map (e ∘ (fun q k => Z k q)) = Measure.pi L
  rw [← Measure.map_map e.measurable (Measurable.of_eval m),h.map_fun_eq_pi_map
    (fun k => (m k).aemeasurable)]
  change (Measure.pi R).map e = Measure.pi L
  rw [u,Measure.map_map e.measurable e.symm.measurable]
  simp

end ArrayLaw
end KacLandau.SDE.Driver
end

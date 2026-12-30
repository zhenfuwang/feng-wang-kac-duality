import KacLandau.SDEJointProjection

/-! # The conditional vector increment laws determine every joint grid law -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

def delta (Y : Channel n → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (q : Ω) (c : Channel n) :=
  Y c t q - Y c s q

def view (Y : Channel n → ℝ≥0 → Ω → ℝ) (q : Ω) (t : ℝ≥0) (c : Channel n) := Y c t q

abbrev stepLaw (n : ℕ) (r : ℝ≥0) := Measure.pi (fun _ : Channel n => gaussianReal 0 r)

/-- The increment law and independence refer to the whole vector of upper-triangle
coordinates at once. -/
structure IncrementsLaw (Y : Channel n → ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) : Prop where
  adapted : ∀ c, StronglyAdapted F (Y c)
  origin : ∀ c, Y c 0 =ᵐ[μ] 0
  law : ∀ s t, s ≤ t → HasLaw (delta Y s t) (stepLaw n (t-s)) μ
  indep : ∀ s t, s ≤ t →
    Indep (F s) (MeasurableSpace.comap (delta Y s t) inferInstance) μ

def appendAt (n : ℕ) (I : Finset ℝ≥0) (s t : ℝ≥0)
    (z : (↥I → Channel n → ℝ) × (Channel n → ℝ))
    (j : ↥(insert t I)) (c : Channel n) : ℝ :=
  if h : j.val ∈ I then z.1 ⟨j,h⟩ c else (if h : s ∈ I then z.1 ⟨s,h⟩ c else 0) + z.2 c

theorem append_meas (n : ℕ) (I : Finset ℝ≥0) (s t : ℝ≥0) :
    Measurable (appendAt n I s t) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun c => ?_
  by_cases h : j.val ∈ I
  · simp only [appendAt,dite_eq_left h]
    fun_prop
  by_cases k : s ∈ I <;> simp [appendAt,h,k] <;> fun_prop

namespace IncrementsLaw
variable (a : IncrementsLaw Y F μ)
include a

omit [IsProbabilityMeasure μ] in
theorem view_meas : Measurable (view Y) :=
  Measurable.of_eval fun t => Measurable.of_eval fun c =>
    ((a.adapted c t).measurable.le (F.le t))

omit [IsProbabilityMeasure μ] in
theorem delta_meas (s t : ℝ≥0) : Measurable (delta Y s t) :=
  Measurable.of_eval fun c => ((a.adapted c t).measurable.le (F.le t)).sub
    ((a.adapted c s).measurable.le (F.le s))

omit [IsProbabilityMeasure μ] in
theorem grid_past (I : Finset ℝ≥0) (u : ∀ r ∈ I, r ≤ s) :
    Measurable[F s] (I.restrict ∘ view Y) := by
  have h (i : ↥I) (c : Channel n) : Measurable[F s] (Y c i) :=
    (a.adapted c i).measurable.le (F.mono (u _ i.2))
  let _ : MeasurableSpace Ω := F s
  exact Measurable.of_eval fun i => Measurable.of_eval (h i)

theorem extend (I : Finset ℝ≥0) (l : s ≤ t) (u : ∀ r ∈ I, r ≤ s)
    (v : s ∈ I ∨ s = 0) :
    μ.map ((insert t I).restrict ∘ view Y) =
      ((μ.map (I.restrict ∘ view Y)).prod (stepLaw n (t-s))).map (appendAt n I s t) := by
  have d : IndepFun (I.restrict ∘ view Y) (delta Y s t) μ :=
    indep_of_indep_of_le_left (a.indep s t l) (a.grid_past I u).comap_le
  have g := (a.grid_past I u).le (F.le s)
  have k := a.delta_meas s t
  rw [← (a.law s t l).map_eq,← d.map_prod_eq_prod_map_map g.aemeasurable k.aemeasurable,
    Measure.map_map (append_meas _ _ _ _) (g.prodMk k)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr a.origin] with q z
  funext j c
  by_cases h : j.val ∈ I
  · simp only [Function.comp_apply,appendAt,dite_eq_left h,Finset.restrict_def]
  have r : j.val = t := (Finset.mem_insert.mp j.2).resolve_right h
  simp only [Function.comp_apply,appendAt,dite_eq_right h,Finset.restrict_def,delta,view,r]
  by_cases p : s ∈ I
  · rw [dite_eq_left p]
    simp
  · rw [dite_eq_right p,v.resolve_left p,z,Pi.zero_apply,sub_zero,zero_add]

end IncrementsLaw

end ArrayLaw
end KacLandau.SDE.Driver
end

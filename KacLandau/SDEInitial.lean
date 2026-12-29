import KacLandau.Wiener
import KacLandau.SDE

/-! # Independent initial data and the driving array on one probability space

The sample space carries both the product initial law and the entire
collection of independent paths. This construction precedes solving
the equation for positive times. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace KacLandau.SDE
variable {n : ℕ} {X : Type*} [MeasurableSpace X]

abbrev Source (n : ℕ) (X : Type*) := X × Samples n Wiener.Path

def source (n : ℕ) (P : Measure X) : Measure (Source n X) :=
  P.prod (productLaw n Wiener.law)

instance {P : Measure X} [IsProbabilityMeasure P] : IsProbabilityMeasure (source n P) := by
  unfold source
  infer_instance

def W (c : Channel n) (t : ℝ≥0) (ω : Source n X) := driver Wiener.version c t ω.2

variable (P : Measure X) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem initial_law : HasLaw (Prod.fst : Source n X → X) P (source n P) :=
  measurePreserving_fst.hasLaw

theorem source_brownian (c : Channel n) : IsBrownianReal (W c) (source n P) := by
  have h := driver_brownian Wiener.brownian c
  have m : MeasurePreserving Prod.snd (source n P) (productLaw n Wiener.law) :=
    measurePreserving_snd
  exact ⟨⟨fun I => (h.hasLaw I).comp m.hasLaw⟩,
    m.quasiMeasurePreserving.tendsto_ae.eventually h.cont⟩

theorem source_paths : iIndepFun (fun c (ω : Source n X) t => W c t ω) (source n P) := by
  let D (c : Channel n) (ω : Samples n Wiener.Path) (t : ℝ≥0) := driver Wiener.version c t ω
  have d (c) : Measurable (D c) :=
    Measurable.of_eval fun t => (Wiener.measurable_version t).comp (measurable_pi_apply c)
  have m : MeasurePreserving Prod.snd (source n P) (productLaw n Wiener.law) :=
    measurePreserving_snd
  change iIndepFun (fun c => D c ∘ Prod.snd) (source n P)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun c => ((d c).comp m.measurable).aemeasurable)]
  have r : (source n P).map ((fun ω c => D c ω) ∘ Prod.snd) =
      (productLaw n Wiener.law).map fun ω c => D c ω := by
    rw [← Measure.map_map (Measurable.of_eval d) m.measurable,m.map_eq]
  refine r.trans (((Wiener.paths n).map_fun_eq_pi_map
    (fun c => (d c).aemeasurable)).trans ?_)
  congr 1
  funext c
  rw [← Measure.map_map (d c) m.measurable,m.map_eq]

theorem initial_independent :
    IndepFun Prod.fst (fun (ω : Source n X) c t => W c t ω) (source n P) := by
  exact indepFun_prod measurable_id (Y := fun ω c t => driver Wiener.version c t ω)
    (Measurable.of_eval fun c => Measurable.of_eval fun t =>
      (Wiener.measurable_version t).comp (measurable_pi_apply c))

theorem iid_source (n : ℕ) (f₀ : PDF Velocity) :
    let μ := source n (f₀.tensor n).prob
    HasLaw Prod.fst (law n f₀.prob) μ ∧
    IndepFun Prod.fst (fun ω c t => W c t ω) μ ∧
    (∀ c, IsBrownianReal (W c) μ) ∧ iIndepFun (fun c ω t => W c t ω) μ := by
  intro μ
  rw [← PDF.prob_tensor]
  exact ⟨initial_law _,initial_independent _,source_brownian _,source_paths _⟩

/-- A random common initial velocity gives a diagonal solution for every
particle number. A nondegenerate diagonal law is dependent for n ≥ 2. -/
theorem random_diagonal (n : ℕ) (γ T : ℝ) (ν : Measure Velocity) [IsProbabilityMeasure ν] :
    ItoExpansion γ T (fun _ ω _ => ω.1) W (source n ν) := by
  apply stationary γ T _ (Measurable.of_eval fun _ => measurable_fst)
    (fun _ _ _ => rfl) _ (source_brownian ν) (source_paths ν)
  intro c s t _ _ _
  exact indepFun_prod (X := fun x (_ : Fin n) => x)
    (Y := fun ω => driver Wiener.version c t.toNNReal ω - driver Wiener.version c s.toNNReal ω)
    (Measurable.of_eval fun _ => measurable_id)
    (((Wiener.measurable_version _).comp (measurable_pi_apply c)).sub
      ((Wiener.measurable_version _).comp (measurable_pi_apply c)))

end KacLandau.SDE
end

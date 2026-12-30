import KacLandau.SDEJointNoise

/-! # Conditioning future auxiliary functionals on the enlarged filtration -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

namespace Noise
variable {n : ℕ} {s : ℝ≥0} {B : Set (Source n Ω)} {G : Source n Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem prod_mono {F₁ F₂ : MeasurableSpace Ω} {m₁ m₂ : MeasurableSpace (Aux n)}
    (h : F₁ ≤ F₂) (g : m₁ ≤ m₂) : F₁.prod m₁ ≤ F₂.prod m₂ :=
  sup_le_sup (MeasurableSpace.comap_mono h) (MeasurableSpace.comap_mono g)

def enlarged (n : ℕ) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    Filtration (Ω := Source n Ω) ℝ≥0 inferInstance :=
  ⟨fun s => (F s).prod (past n s),fun _ _ l => prod_mono (F.mono l) (past_mono l),
    fun s => prod_mono (F.le s) (past_le s)⟩

def fixed (n : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] :
    Filtration (Ω := Source n Ω) ℝ≥0 inferInstance :=
  ⟨fun s => mΩ.prod (past n s),fun _ _ l => prod_mono le_rfl (past_mono l),
    fun s => prod_mono le_rfl (past_le s)⟩

omit [MeasurableSpace Ω] in
theorem section_left {m : MeasurableSpace Ω} {u : MeasurableSpace (Aux n)}
    (h : MeasurableSet[m.prod u] B) (q : Ω) :
    MeasurableSet[u] ((fun w => (q,w)) ⁻¹' B) :=
  (measurable_const.prodMk measurable_id) h

omit [MeasurableSpace Ω] in
theorem section_right {m : MeasurableSpace Ω} {u : MeasurableSpace (Aux n)}
    (h : MeasurableSet[m.prod u] B) (w : Aux n) :
    MeasurableSet[m] ((fun q => (q,w)) ⁻¹' B) :=
  (measurable_id.prodMk measurable_const) h

theorem factor {g : Aux n → ℝ} {D : Set (Aux n)}
    (b : MeasurableSet[past n s] D) (v : AEStronglyMeasurable[future n s] g (ν n)) :
    (∫ w in D, g w ∂ν n) = ∫ _ in D, (∫ w, g w ∂ν n) ∂ν n := by
  obtain ⟨f,m,h⟩ := v
  have e := (indep_of_indep_of_le_right (split n s) m.measurable.comap_le).indicator_indepFun
    (1:ℝ) b
  have j := past_le s _ b
  have p := e.integral_fun_mul_eq_mul_integral
    (aestronglyMeasurable_const.indicator j) (m.mono (future_le s)).aestronglyMeasurable
  rw [show (fun w => D.indicator (fun _ => (1:ℝ)) w * f w) = D.indicator f by
    ext w; by_cases hw : w ∈ D <;> simp [hw]] at p
  simp only [integral_indicator j,setIntegral_const,smul_eq_mul,
    mul_one] at p
  rw [integral_congr_ae (ae_restrict_of_ae h),integral_congr_ae h,setIntegral_const,
    smul_eq_mul]
  exact p

theorem project (b : MeasurableSet[fixed n Ω s] B) (i : Integrable G (source n μ))
    (v : ∀ᵐ q ∂μ, AEStronglyMeasurable[future n s] (fun w => G (q,w)) (ν n)) :
    (∫ z in B, G z ∂source n μ) =
    ∫ z in B, (∫ w, G (z.1,w) ∂ν n) ∂source n μ := by
  have j := (fixed n Ω).le s _ b
  have k : Integrable (fun z : Source n Ω => ∫ w, G (z.1,w) ∂ν n) (source n μ) :=
    i.integral_prod_left.comp_fst (ν n)
  rw [← integral_indicator j,← integral_indicator j,source,integral_prod _ (i.indicator j),
    integral_prod _ (k.indicator j)]
  apply integral_congr_ae
  filter_upwards [v] with q h
  have r := section_left b q
  have p := factor r h
  rw [← integral_indicator (past_le s _ r),← integral_indicator (past_le s _ r)] at p
  exact p

theorem project_eq {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (b : MeasurableSet[enlarged n F s] B) (i : Integrable G (source n μ))
    (v : ∀ᵐ q ∂μ, AEStronglyMeasurable[future n s] (fun w => G (q,w)) (ν n))
    {r : ℝ} (a : ∀ C, MeasurableSet[F s] C →
      (∫ z in Prod.fst ⁻¹' C, G z ∂source n μ) = μ.real C * r) :
    (∫ z in B, G z ∂source n μ) = (source n μ).real B * r := by
  let f (q : Ω) := ∫ w, G (q,w) ∂ν n
  have h (C : Set Ω) (c : MeasurableSet[F s] C) :
      (∫ q in C, f q ∂μ) = ∫ _ in C, r ∂μ := by
    have u := a C c
    rw [show (Prod.fst ⁻¹' C : Set (Source n Ω)) = C ×ˢ univ by ext; simp,
      source,setIntegral_prod _ i.integrableOn] at u
    simpa only [f,setIntegral_univ,setIntegral_const,smul_eq_mul] using u
  have j := (enlarged n F).le s _ b
  have k : Integrable (fun z : Source n Ω => f z.1) (source n μ) :=
    i.integral_prod_left.comp_fst (ν n)
  rw [project (prod_mono (F.le s) le_rfl _ b) i v,
    ← smul_eq_mul,← setIntegral_const,← integral_indicator j,← integral_indicator j,
    source,integral_prod_symm _ (k.indicator j),integral_prod_symm _ ((integrable_const r).indicator j)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have u := section_right b w
  have p := h _ u
  rw [← integral_indicator (F.le s _ u),← integral_indicator (F.le s _ u)] at p
  exact p

end Noise

end Terminal
end KacLandau.SDE.Driver
end

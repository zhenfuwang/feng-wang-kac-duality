import KacLandau.SDEContinuity
import Mathlib.Probability.Martingale.Basic

/-! # Testing against the full natural filtration -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.SDE.Approx

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

theorem extend_preimages {E : Type*} [MeasurableSpace E] (X : Ω → E) (m : Measurable X)
    (i : Integrable f μ) (z : ∫ r, f r ∂μ = 0)
    {S : Set (Set E)} (e : ‹MeasurableSpace E› = MeasurableSpace.generateFrom S)
    (p : IsPiSystem S) (b : ∀ A ∈ S, ∫ r in X ⁻¹' A, f r ∂μ = 0) :
    ∀ A, MeasurableSet A → ∫ r in X ⁻¹' A, f r ∂μ = 0 := by
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => ∫ r in X ⁻¹' A, f r ∂μ = 0) e p (by simp) (fun A ha => b A ha) ?_ ?_
  · intro A ha h
    rw [preimage_compl,setIntegral_compl (m ha) i,z,h,sub_zero]
  · intro A d h g
    rw [preimage_iUnion,integral_iUnion (fun j => m (h j))
      (fun j k a => (d a).preimage X) i.integrableOn]
    simp [g]

theorem finite_preimages {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (X : Ω → E) (m : Measurable X) (i : Integrable f μ) (z : ∫ r, f r ∂μ = 0)
    (h : ∀ w : Test E, Continuous w.val → (∫ r, f r * w (X r) ∂μ) = 0) :
    ∀ A, MeasurableSet A → ∫ r in X ⁻¹' A, f r ∂μ = 0 := by
  refine extend_preimages X m i z ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_
  intro A a
  change IsClosed A at a
  rcases A.eq_empty_or_nonempty with e|u
  · simp [e]
  let g (j : ℕ) (x : E) := max 0 (1 - (j:ℝ) * Metric.infDist x A)
  have c (j) : Continuous (g j) := continuous_const.max
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt _)))
  let w (j) : Test E := ⟨g j,(c j).measurable,fun x => ⟨le_max_left _ _,
    max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩⟩
  rw [← integral_indicator (m a.measurableSet)]
  refine tendsto_nhds_unique (f := fun j => ∫ r, f r * w j (X r) ∂μ) (l := atTop) ?_
    (tendsto_const_nhds.congr fun j => (h (w j) (c j)).symm)
  refine tendsto_integral_of_dominated_convergence (fun r => ‖f r‖)
    (fun j => ((w j |>.comp m).mul i).1) i.norm ?_ ?_
  · exact fun j => ae_of_all _ fun r => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((w j).norm_le _)
  refine ae_of_all _ fun r => tendsto_const_nhds.congr' ?_
  by_cases y : X r ∈ A
  · exact .of_forall fun j => by simp [w,g,Metric.infDist_zero_of_mem y,y]
  have v := (a.notMem_iff_infDist_pos u).mp y
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / Metric.infDist (X r) A))] with j hj
  have t := sub_nonpos.mpr ((div_le_iff₀ v).mp hj)
  simp [w,g,y,max_eq_left t]

variable {n : ℕ}

theorem natural_history {X : ℝ≥0 → Ω → Config n} (m : ∀ t, StronglyMeasurable (X t))
    (s : ℝ≥0) (i : Integrable f μ)
    (h : ∀ k : ℕ, ∀ u : Fin k → Iic s, ∀ w : Test (Fin k → Config n), Continuous w.val →
      (∫ r, f r * w (fun j => X (u j) r) ∂μ) = 0) :
    ∀ A, MeasurableSet[Filtration.natural X m s] A → ∫ r in A, f r ∂μ = 0 := by
  let U (r : Ω) (t : Iic s) := X t r
  have z := h 0 Fin.elim0 (Test.one _) continuous_const
  simp only [Test.one,mul_one] at z
  have y : Measurable U := Measurable.of_eval fun t => (m t).measurable
  intro A hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨B,b,rfl⟩ := hA
  refine extend_preimages U y i z generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ B b
  intro D d
  obtain ⟨I,S,j,rfl⟩ := (mem_measurableCylinders _).mp d
  let e := Fintype.equivFin I
  let u : Fin (Fintype.card I) → Iic s := fun k => (e.symm k).val
  let L (x : Fin (Fintype.card I) → Config n) := fun k : I => x (e k)
  have l : Measurable L := Measurable.of_eval fun _ => measurable_pi_apply _
  have r : U ⁻¹' cylinder I S = (fun q k => X (u k) q) ⁻¹' (L ⁻¹' S) := by
    ext q
    change I.restrict (U q) ∈ S ↔ L (fun k => X (u k) q) ∈ S
    simp [L,u,U]
    rfl
  rw [r]
  exact finite_preimages _ (Measurable.of_eval fun k => (m (u k)).measurable) i z (h _ u)
    _ (l j)

end KacLandau.SDE.Approx
end

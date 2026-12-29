import KacLandau.Product
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Probability densities and their tensor products -/

noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace KacLandau

structure PDF (X : Type*) [MeasureSpace X] where
  val : X → ℝ
  meas : Measurable val
  nonneg : ∀ x, 0 ≤ val x
  int : Integrable val
  mass : ∫ x, val x = 1

namespace PDF

variable {X : Type*} [MeasureSpace X]
instance : CoeFun (PDF X) (fun _ => X → ℝ) := ⟨PDF.val⟩

variable (f : PDF X)

@[fun_prop] theorem measurable : Measurable fun x => f x := f.meas

def prob : Measure X := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem ac : f.prob ≪ volume := withDensity_absolutelyContinuous _ _

theorem apply {s : Set X} (hs : MeasurableSet s) :
    f.prob s = ENNReal.ofReal (∫ x in s, f x) := by
  rw [prob,withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal f.int.integrableOn
    (ae_of_all _ f.nonneg)]

instance : IsProbabilityMeasure f.prob where
  measure_univ := by rw [f.apply MeasurableSet.univ, setIntegral_univ, f.mass, ENNReal.ofReal_one]

theorem real_apply {s : Set X} (hs : MeasurableSet s) :
    f.prob.real s = ∫ x in s, f x := by
  rw [measureReal_def,f.apply hs, ENNReal.toReal_ofReal (integral_nonneg f.nonneg)]

theorem expect (g : X → ℝ) : ∫ x, g x ∂f.prob = ∫ x, f x * g x := by
  rw [prob,integral_withDensity_eq_integral_toReal_smul f.meas.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (f.nonneg _), smul_eq_mul]

theorem expect_int {g : X → ℝ} :
    Integrable g f.prob ↔ Integrable (fun x => f x * g x) := by
  rw [prob,integrable_withDensity_iff_integrable_smul' f.meas.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (f.nonneg _), smul_eq_mul]

theorem prob_pos : ∀ᵐ x ∂f.prob, 0 < f x := by
  rw [ae_iff]
  have m : MeasurableSet {x | ¬ 0 < f x} := (measurableSet_lt measurable_const f.meas).compl
  rw [f.apply m]
  suffices h : ∫ x in {x | ¬ 0 < f x}, f x = 0 by rw [h,ENNReal.ofReal_zero]
  refine (integral_congr_ae ?_).trans (integral_zero X ℝ)
  filter_upwards [ae_restrict_mem m] with x hx
  exact le_antisymm (not_lt.mp hx) (f.nonneg x)

theorem expect_pair [SigmaFinite (volume : Measure X)] (g : X × X → ℝ) :
    ∫ z, g z ∂f.prob.prod f.prob = ∫ z, (f z.1 * f z.2) * g z := by
  rw [prob,prod_withDensity f.meas.ennreal_ofReal f.meas.ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_mul (f.nonneg _)]
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun z : X × X => f z.1 * f z.2) by fun_prop).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (f.nonneg _) (f.nonneg _)),
    smul_eq_mul]
  rfl

theorem expect_pair_int [SigmaFinite (volume : Measure X)] {g : X × X → ℝ} :
    Integrable g (f.prob.prod f.prob) ↔ Integrable (fun z => (f z.1 * f z.2) * g z) := by
  rw [prob,prod_withDensity f.meas.ennreal_ofReal f.meas.ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_mul (f.nonneg _)]
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun z : X × X => f z.1 * f z.2) by fun_prop).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (f.nonneg _) (f.nonneg _)),
    smul_eq_mul]
  rfl

variable [SigmaFinite (volume : Measure X)]

/-- The ordinary Lebesgue density of the independent product of n particles. -/
def tensor (n : ℕ) : PDF (Fin n → X) where
  val x := ∏ i, f (x i)
  meas := Finset.measurable_fun_prod _ fun i _ => f.meas.comp (measurable_pi_apply i)
  nonneg _ := prod_nonneg fun i _ => f.nonneg _
  int := Integrable.fintype_prod (μ := fun _ => volume) fun _ => f.int
  mass := by
    rw [volume_pi, integral_fintype_prod_eq_pow f.val, f.mass, one_pow]

@[simp] theorem tensor_apply {n : ℕ} (x : Fin n → X) : f.tensor n x = ∏ i, f (x i) := rfl

@[simp] theorem prob_tensor (n : ℕ) : (f.tensor n).prob = law n f.prob := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [(f.tensor n).apply (MeasurableSet.univ_pi hs)]
  simp_rw [tensor_apply, f.apply (hs _)]
  rw [volume_pi,Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun _ => f.val),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg f.nonneg)]

theorem tensor_int {n : ℕ} {g : (Fin n → X) → ℝ} :
    Integrable g (law n f.prob) ↔ Integrable (fun x => (∏ i, f (x i)) * g x) := by
  rw [← prob_tensor,expect_int]
  rfl

theorem tensor_expect {n : ℕ} (g : (Fin n → X) → ℝ) :
    ∫ x, g x ∂law n f.prob = ∫ x, (∏ i, f (x i)) * g x := by
  rw [← prob_tensor,expect]
  rfl

end PDF
end KacLandau
end

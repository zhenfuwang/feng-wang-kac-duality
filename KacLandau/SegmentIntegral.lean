import KacLandau.PairIntegral

/-! # The local singularity times the segment average -/

noncomputable section
open MeasureTheory Set
namespace KacLandau

def nearPair (D : Velocity → ℝ) (z : Velocity × Velocity) :=
  singular (z.1-z.2) * average D z.1 z.2

def nearAt (D : Velocity → ℝ) (t : ℝ) (z : Velocity × Velocity) :=
  singular (z.1-z.2) * D (along z.1 z.2 t)

variable {D : Velocity → ℝ} (h : Rapid D) (n : ∀ x, 0 ≤ D x)
include h n

theorem nearAt_bound (t : ℝ) :
    Integrable (nearAt D t) ∧
    (∫ z, nearAt D t z) ≤ (∫ v, singular v) * ∫ v, D v := by
  let G : Velocity × Velocity → ℝ := fun z => singular z.1 * D (t • z.1 + z.2)
  have m : Measurable G := ((localPow_meas _).comp measurable_fst).mul
    (h.cont.measurable.comp (by fun_prop : Measurable (fun z : Velocity × Velocity => t • z.1 + z.2)))
  have b (x : Velocity) : Integrable (fun y => G (x,y)) ∧ (∫ y, G (x,y)) ≤ singular x * ∫ v, D v := by
    refine ⟨(h.integrable.comp_add_left (t • x)).const_mul (singular x),?_⟩
    simp only [G,integral_const_mul,integral_add_left_eq_self,le_rfl]
  obtain ⟨i,c⟩ := prod_bound (μ := volume) (ν := volume) m.aestronglyMeasurable
    (fun z => mul_nonneg (singular_nn _) (n _)) (singular_int.mul_const _) (ae_of_all _ b)
  have e := measurePreserving_sub_prod (volume : Measure Velocity) volume
  refine ⟨e.integrable_comp_of_integrable i,?_⟩
  rw [integral_mul_const] at c
  refine le_trans (le_of_eq ?_) c
  exact (integral_map e.measurable.aemeasurable m.aestronglyMeasurable).symm.trans
    (by erw [e.map_eq])

theorem nearPair_bound :
    Integrable (nearPair D) ∧
    (∫ z, nearPair D z) ≤ (∫ v, singular v) * ∫ v, D v := by
  let G : ℝ × (Velocity × Velocity) → ℝ := fun z => nearAt D z.1 z.2
  have m : Measurable G := by
    have d := h.cont.measurable
    unfold G nearAt along singular
    fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ,Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  obtain ⟨i,c⟩ := prod_bound (μ := μ) (ν := volume) m.aestronglyMeasurable
    (fun _ => mul_nonneg (singular_nn _) (n _)) (integrable_const _)
    (ae_of_all _ (nearAt_bound h n))
  have e : nearPair D = fun z => ∫ t, G (t,z) ∂μ := by
    funext z
    simp only [nearPair,average,μ,G,nearAt,integral_const_mul]
  rw [e]
  refine ⟨i.integral_prod_right,?_⟩
  rw [← integral_prod_symm G i]
  unfold μ at c
  simpa only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] using c

end KacLandau
end

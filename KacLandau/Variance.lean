import KacLandau.Product

/-! # Second moment estimates for empirical averages -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {ι : Type*} [Fintype ι]

theorem integral_abs_le_sqrt {f : X → ℝ} [IsProbabilityMeasure μ]
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  let a := ∫ x, |f x| ∂μ
  have h := integral_mono
    (hf.abs.const_mul (2*a)) (hf₂.add (integrable_const (a^2)))
    (fun x => show 2*a*|f x| ≤ f x ^ 2 + a^2 by nlinarith [sq_nonneg (|f x| - a),sq_abs (f x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hf₂ (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  apply Real.le_sqrt_of_sq_le
  change a^2 ≤ _
  change 2*a*a ≤ _ at h
  linarith

theorem integrable_mul_sq {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  apply (hf₂.add hg₂).mono' (hf.mul hg)
  refine ae_of_all μ fun x => ?_
  simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|),sq_abs (f x),sq_abs (g x),sq_nonneg (f x),sq_nonneg (g x)]

theorem sum_abs_bound [IsProbabilityMeasure μ] (z : ι → X → ℝ)
    (hz : ∀ i, Integrable (z i) μ)
    (hz₂ : ∀ i, Integrable (fun x => z i x ^ 2) μ)
    {D : ℝ} (hd : ∀ i, ∑ j, ∫ x, z i x * z j x ∂μ ≤ D) :
    ∫ x, |∑ i, z i x| ∂μ ≤ √((Fintype.card ι : ℝ) * D) := by
  have hm (i j : ι) : Integrable (fun x => z i x * z j x) μ :=
    integrable_mul_sq (hz i).aestronglyMeasurable (hz j).aestronglyMeasurable (hz₂ i) (hz₂ j)
  have hs (i : ι) : Integrable (fun x => ∑ j, z i x * z j x) μ :=
    integrable_finsetSum univ fun j _ => hm i j
  have h (x : X) : (∑ i, z i x)^2 = ∑ i, ∑ j, z i x * z j x := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  apply (integral_abs_le_sqrt (integrable_finsetSum univ fun i _ => hz i) ?_).trans
  · apply Real.sqrt_le_sqrt
    simp_rw [h]
    rw [integral_finsetSum _ fun i _ => hs i]
    simp_rw [integral_finsetSum _ fun j _ => hm _ j]
    simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ _ D (fun i _ => hd i)
  · simp_rw [h]
    exact integrable_finsetSum _ fun i _ => hs i

theorem avg_abs_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : ι → X → Y) (hr : ∀ i, MeasurePreserving (r i) μ ν)
    (hrr : ∀ i j, i ≠ j → MeasurePreserving (fun x => (r i x, r j x)) μ (ν.prod ν))
    {f : Y → ℝ} (hf : Integrable f ν) (hf₂ : Integrable (fun x => f x ^ 2) ν)
    (h0 : ∫ x, f x ∂ν = 0) {C : ℝ} (hc : ∫ x, f x ^ 2 ∂ν ≤ C) :
    ∫ x, |(∑ i, f (r i x)) / Fintype.card ι| ∂μ ≤ √(C / Fintype.card ι) := by
  classical
  have h (i : ι) : ∑ j, ∫ x, f (r i x) * f (r j x) ∂μ ≤ C := by
    rw [sum_eq_single i]
    · simp_rw [← sq]
      rw [mp_int (hr i) hf₂]
      exact hc
    · intro j _ ne
      rw [independent_mul (hrr i j ne.symm) hf hf, h0, zero_mul]
    · simp
  have hs := sum_abs_bound (fun i x => f (r i x))
    (fun i => (hr i).integrable_comp_of_integrable hf)
    (fun i => (hr i).integrable_comp_of_integrable hf₂) h
  simp_rw [abs_div, Nat.abs_cast]
  rw [integral_div]
  by_cases n : Fintype.card ι = 0
  · simp [n]
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  refine (div_le_div_of_nonneg_right hs hn.le).trans ?_
  rw [show √((Fintype.card ι : ℝ) * C) / (Fintype.card ι : ℝ) =
      √((Fintype.card ι : ℝ) * C / (Fintype.card ι : ℝ)^2) by
        rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hn.le]]
  apply Real.sqrt_le_sqrt
  field_simp
  exact le_rfl

def empirical (f : X → ℝ) {n : ℕ} (x : Fin n → X) := (∑ i, f (x i)) / (n:ℝ)

theorem empirical_int [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (n : ℕ) : Integrable (@empirical X f n) (law n μ) :=
  (integrable_finsetSum univ fun i _ => (mp_eval μ i).integrable_comp_of_integrable hf).div_const _

theorem integral_empirical [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) {n : ℕ} (hn : 0 < n) :
    ∫ x, empirical f x ∂law n μ = ∫ y, f y ∂μ := by
  unfold empirical
  rw [integral_div, integral_finsetSum univ (f := fun (i : Fin n) (x : Fin n → X) => f (x i)) fun i _ => (mp_eval μ i).integrable_comp_of_integrable hf]
  simp_rw [mp_int (mp_eval μ _) hf]
  simp [hn.ne']

theorem empirical_abs [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (h0 : ∫ x, f x ∂μ = 0) (n : ℕ) :
    ∫ x, |empirical f x| ∂law n μ ≤ √((∫ y, f y ^ 2 ∂μ) / n) := by
  simpa only [Fintype.card_fin, empirical] using
    avg_abs_bound (fun (i : Fin n) (x : Fin n → X) => x i) (mp_eval μ)
      (fun _ _ ne => mp_pair μ ne) hf hf₂ h0 le_rfl

theorem empirical_abs_lim [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (h0 : ∫ x, f x ∂μ = 0) :
    Tendsto (fun n => ∫ x, |empirical f x| ∂law n μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (empirical_abs hf hf₂ h0)
  simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (∫ y, f y ^ 2 ∂μ)).sqrt

end KacLandau
end

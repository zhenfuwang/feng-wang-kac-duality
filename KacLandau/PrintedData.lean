import KacLandau.PrintedDataBounds

/-! # Normalization with the exact mass factor of the printed formula -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

variable {ε : ℝ} (P : PDF Velocity) (p : 0 < ε)

def raw := printedInitial cutoffProfile (mollify P p).val ε

theorem raw_smooth : ContDiff ℝ ∞ (raw P p) :=
  smooth_initial profile_smooth profile_zero P p

theorem raw_int : Integrable (raw P p) :=
  integrable_initial profile_truncation profile_smooth.continuous P p

theorem raw_lower (v : Velocity) : ε * Real.exp (-(‖v‖^2)) ≤ raw P p v :=
  lower_initial profile_truncation P p v

theorem raw_upper : ∃ C > 0, ∀ v, raw P p v ≤ C * Real.exp (-(‖v‖^2)) :=
  upper_initial profile_truncation P p

theorem raw_pos (v : Velocity) : 0 < raw P p v :=
  (mul_pos p (Real.exp_pos _)).trans_le (raw_lower P p v)

theorem raw_cap : ∃ M > 0, ∀ v, raw P p v ≤ M := by
  obtain ⟨M,m,b⟩ := raw_upper P p
  exact ⟨M,m,fun v => (b v).trans (mul_le_of_le_one_right m.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))⟩

def Z := ∫ v, raw P p v

theorem Z_pos : 0 < Z P p :=
  integral_pos_of_integrable_nonneg_nonzero (raw_smooth P p).continuous (raw_int P p)
    (fun v => (raw_pos P p v).le) (raw_pos P p 0).ne'

theorem Z_lower :
    volume.real (Metric.ball (0:Velocity) 1) * (ε⁻¹)^2 ≤ Z P p :=
  printed_mass_lower (fun r h => profile_zero r h.2) (fun r _ => profile_truncation.unit r)
    (mollify P p).nonneg p (raw_int P p)

def normLaw : PDF Velocity where
  val v := raw P p v / Z P p
  meas := (raw_smooth P p).continuous.measurable.div_const _
  nonneg v := div_nonneg (raw_pos P p v).le (Z_pos P p).le
  int := (raw_int P p).div_const _
  mass := by rw [integral_div]; exact div_self (Z_pos P p).ne'

theorem normLaw_apply (v : Velocity) : normLaw P p v = raw P p v / Z P p := rfl

theorem normLaw_smooth : ContDiff ℝ ∞ (normLaw P p).val :=
  (raw_smooth P p).div_const _

theorem normLaw_pos (v : Velocity) : 0 < normLaw P p v :=
  div_pos (raw_pos P p v) (Z_pos P p)

theorem normLaw_cap : ∃ M > 0, ∀ v, normLaw P p v ≤ M := by
  obtain ⟨M,m,b⟩ := raw_cap P p
  exact ⟨M / Z P p,div_pos m (Z_pos P p),fun v =>
    div_le_div_of_nonneg_right (b v) (Z_pos P p).le⟩

theorem raw_tensor (n : ℕ) (x : Config n) :
    (Z P p)^n * (normLaw P p).tensor n x = ∏ i, raw P p (x i) := by
  simp only [PDF.tensor_apply,normLaw_apply,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Z_pos P p).ne')

theorem raw_product (x : Config 2) :
    (Z P p)^2 * (normLaw P p).tensor 2 x = raw P p (x 0) * raw P p (x 1) := by
  rw [raw_tensor,Fin.prod_univ_two]

end KacLandau.Appendix.Printed
end

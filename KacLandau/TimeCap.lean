import KacLandau.WeakTests

/-! # Recovering the density bound at every time from an essential bound

The time-continuous representative is taken in duality with smooth spatial
tests, as in the weak Cauchy problem. No continuity in the L∞ norm is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {P : PDF X} {F : ℝ → PDF X} {M T : ℝ}

theorem PDF.simultaneous {g : X → ℝ} (i : Integrable g) (j : Integrable g P.prob)
    {ε : ℝ} (e : 0 < ε) :
    ∃ φ : X → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
      (∫ v, |g v - φ v|) + (∫ v, |g v - φ v| ∂P.prob) ≤ ε := by
  have : IsFiniteMeasureOnCompacts (volume + P.prob) :=
    ⟨fun _ h => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨h.measure_lt_top,measure_lt_top _ _⟩⟩
  have aux {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (k : Integrable g μ) :
      ∃ φ : X → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ (∫ v, |g v - φ v| ∂μ) ≤ ε := by
    let _ : MeasureSpace X := { volume := μ }
    exact lOne_approx k e
  obtain ⟨φ,c,d,b⟩ := aux (i.add_measure j)
  rw [integral_add_measure (i.sub' (d.continuous.integrable_of_hasCompactSupport c)).abs
    (j.sub' (d.continuous.integrable_of_hasCompactSupport c)).abs] at b
  exact ⟨φ,c,d,b⟩

theorem PDF.test_cap (m : 1 ≤ M) (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ v, φ v ∂P.prob) ≤ M * ∫ v, |φ v|) : ∀ᵐ v, P v ≤ M := by
  let A := {v | M < P v}
  let g := A.indicator (fun _ => (1:ℝ))
  have b : MeasurableSet A := measurableSet_lt measurable_const P.meas
  have p (v) : 0 ≤ g v := indicator_nonneg (fun _ _ => zero_le_one) v
  have i : Integrable g := P.int.mono_nonneg (measurable_const.indicator b).aestronglyMeasurable
    (ae_of_all _ p) (ae_of_all _ fun v => by
      by_cases hv : v ∈ A
      · rw [show g v = 1 from indicator_of_mem hv _]
        exact m.trans (le_of_lt hv)
      rw [show g v = 0 from indicator_of_notMem hv _]
      exact P.nonneg v)
  have j : Integrable g P.prob := (integrable_const _).indicator b
  have u : (∫ v, g v ∂P.prob) ≤ M * ∫ v, g v := by
    apply le_of_forall_pos_le_add
    intro ε he
    have hM := zero_lt_one.trans_le m
    obtain ⟨φ,c,d,k⟩ := PDF.simultaneous i j (div_pos he hM)
    have a := (le_div_iff₀ hM).mp k
    have y : (∫ v, |φ v|) - (∫ v, g v) ≤ ∫ v, |g v - φ v| := by
      have l : Integrable φ := d.continuous.integrable_of_hasCompactSupport c
      rw [← integral_sub l.abs i]
      refine integral_mono (l.abs.sub' i) (i.sub' l).abs (fun v => ?_)
      simp only
      rw [abs_sub_comm]
      simpa only [abs_of_nonneg (p v)] using abs_sub_abs_le_abs_sub (φ v) (g v)
    have z : (∫ v, g v ∂P.prob) - (∫ v, φ v ∂P.prob) ≤ ∫ v, |g v - φ v| ∂P.prob := by
      rw [← integral_sub j (d.continuous.integrable_of_hasCompactSupport c)]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    have y' := mul_le_mul_of_nonneg_left y hM.le
    have z' := le_mul_of_one_le_left (integral_nonneg (μ := P.prob)
      (fun v => abs_nonneg (g v - φ v))) m
    linarith only [h φ d c,a,y',z,z']
  have a : 0 ≤ᵐ[volume] (fun v => P v * g v - M * g v) := by
    refine ae_of_all _ fun v => sub_nonneg.mpr ?_
    by_cases hv : v ∈ A
    · exact mul_le_mul_of_nonneg_right (le_of_lt hv) (p v)
    simp [g,hv]
  have l := P.expect_int.mp j
  rw [P.expect,← integral_const_mul,← sub_nonpos,← integral_sub l (i.const_mul M)] at u
  have z := (integral_eq_zero_iff_of_nonneg_ae a (l.sub' (i.const_mul M))).mp
    (u.antisymm (integral_nonneg_of_ae a))
  filter_upwards [z] with v hv
  by_contra! hh
  have hg : v ∈ A := hh
  simp only [g,indicator_of_mem hg,mul_one,Pi.zero_apply] at hv
  linarith

/-- A bound initially valid for almost every t extends to the weakly
continuous representative, including both endpoints. -/
theorem cap_of_weak_cont (hT : 0 < T)
    (b : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, F t x ≤ M)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContinuousOn (fun t => ∫ v, φ v ∂(F t).prob) (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x, F t x ≤ max 1 M := by
  apply PDF.test_cap (le_max_left _ _)
  intro φ d k
  let B := max 1 M * ∫ v, |φ v|
  let y (s) := ∫ v, φ v ∂(F s).prob
  have e : (fun s => min (y s) B) =ᵐ[volume.restrict (Icc 0 T)] y := by
    filter_upwards [b] with s hs
    have p : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := F s) p
      (hs.mono fun _ hx => hx.trans (le_max_right _ _))
    apply min_eq_left
    unfold y B
    rw [a.expect]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (pair_le (d.continuous.integrable_of_hasCompactSupport k) a.test)) p.le
  have c := h φ d k
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq e (c.inf continuousOn_const) c
    (by rw [interior_Icc,closure_Ioo hT.ne]) ht)

end KacLandau
end

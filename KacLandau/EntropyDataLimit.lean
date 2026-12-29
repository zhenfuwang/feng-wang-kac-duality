import KacLandau.EntropyDataSequence

/-!
# Entropy and energy convergence of the normalized positive densities

Summability in the weighted norm gives a common integrable majorant
for the weighted densities. The Gaussian reference inequality then
controls negative entropy on the unbounded velocity space.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Appendix

variable {P : PDF Velocity} {Q : ℕ → PDF Velocity} {M : ℝ}

theorem weighted_envelope (ip : Integrable kinetic P.prob)
    (a : ∀ j, Integrable (fun x => |Q j x - P x| * size x) ∧
      (∫ x, |Q j x - P x| * size x) ≤ (1/2)^j) :
    ∃ D : Velocity → ℝ, Integrable D ∧
      ∀ᵐ x, (∀ j, Q j x * size x ≤ D x) ∧ Tendsto (fun j => Q j x) atTop (𝓝 (P x)) := by
  let f (j : ℕ) (x : Velocity) := |Q j x - P x| * size x
  have nn (j x) : 0 ≤ f j x := mul_nonneg (abs_nonneg _) (size_pos _).le
  let E (x : Velocity) := ∑' j, ENNReal.ofReal (f j x)
  have u (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f j x)) volume :=
    (a j).1.aemeasurable.ennreal_ofReal
  have me : AEMeasurable E volume := AEMeasurable.tsum u
  have b : (∫⁻ x, E x) ≤ ENNReal.ofReal (∑' j : ℕ, (1/2:ℝ)^j) := by
    unfold E
    rw [lintegral_tsum u,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (a j).1 (ae_of_all _ (nn j))]
    exact ENNReal.ofReal_le_ofReal (a j).2
  have h := (b.trans_lt ENNReal.ofReal_lt_top).ne
  have d := integrable_toReal_of_lintegral_ne_top me h
  refine ⟨_,(size_integral ip).add d,?_⟩
  filter_upwards [ae_lt_top' me h] with x hx
  have k : Summable (fun j => f j x) := by
    simpa only [ENNReal.toReal_ofReal (nn _ _)] using
      (ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (f j x)) hx.ne)
  refine ⟨fun j => ?_,?_⟩
  · have y : f j x ≤ (E x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (ENNReal.le_tsum j)
    have r := mul_le_mul_of_nonneg_right (le_abs_self (Q j x - P x)) (size_pos x).le
    change Q j x * size x ≤ P x * size x + (E x).toReal
    unfold f at y
    linarith
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
    rw [Real.dist_eq]
    exact le_mul_of_one_le_right (abs_nonneg _) (size_ge x)) k.tendsto_atTop_zero

theorem entropy_majorant {x : Velocity} {u D : ℝ} (p : 0 ≤ u) (e : 1 ≤ M)
    (b : u ≤ M) (d : u * size x ≤ D) :
    ‖u * log u‖ ≤ (log M + 1) * D + exp (-kinetic x) := by
  have q := log_weight_le u (exp (-kinetic x)) p (exp_pos _)
  rw [log_exp] at q
  have h := (le_mul_of_one_le_right p (size_ge x)).trans d
  have r := mul_le_mul_of_nonneg_left h (log_nonneg e)
  have z := mul_nonneg p (log_nonneg e)
  have l := exp_pos (-kinetic x)
  unfold size at d
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨by linarith,?_⟩
  rcases p.eq_or_lt with y|y
  · rw [← y,zero_mul]
    linarith
  linarith [mul_le_mul_of_nonneg_left (log_le_log y b) p]

theorem weighted_limit (ip : Integrable kinetic P.prob) (m : 0 ≤ M)
    (h : InitialApproximation P M Q) (a : ∀ j, Integrable (fun x => |Q j x - P x| * size x) ∧
      (∫ x, |Q j x - P x| * size x) ≤ (1/2)^j) :
    (∀ j, Integrable kinetic (Q j).prob) ∧
    Tendsto (fun j => ∫ x, kinetic x ∂(Q j).prob) atTop (𝓝 (∫ x, kinetic x ∂P.prob)) ∧
    Tendsto (fun j => (Q j).entropy) atTop (𝓝 P.entropy) := by
  obtain ⟨D,d,r⟩ := weighted_envelope ip a
  have e : 1 ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  have i (j) : AEStronglyMeasurable (fun x => Q j x * kinetic x) volume :=
    ((Q j).meas.mul kinetic_cont.measurable).aestronglyMeasurable
  have b (j) : ∀ᵐ x, ‖Q j x * kinetic x‖ ≤ D x := by
    filter_upwards [r] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg ((Q j).nonneg x) (kinetic_nn x))]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      ((Q j).nonneg x)).trans (hx.1 j)
  refine ⟨fun j => (Q j).expect_int.mpr (d.mono' (i j) (b j)),?_,?_⟩
  · simp only [PDF.expect]
    exact tendsto_integral_of_dominated_convergence D i d b
      (r.mono fun x hx => hx.2.mul_const (kinetic x))
  have g : Integrable (fun x => exp (-kinetic x)) := by
    simpa only [one_mul] using gaussian_int 1 one_pos
  exact tendsto_integral_of_dominated_convergence _
    (fun j => ((Q j).meas.mul (Q j).meas.log).aestronglyMeasurable)
    ((d.const_mul (log (initialCap M)+1)).add g)
    (fun j => r.mono fun x hx => entropy_majorant ((Q j).nonneg x) e (h.cap j x) (hx.1 j))
    (r.mono fun _ hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx.2)

end KacLandau.Appendix
end

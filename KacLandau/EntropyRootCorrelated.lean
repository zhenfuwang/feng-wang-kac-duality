import KacLandau.EntropyRootPrepare

/-! # Convergence of energy, entropy and test integrals for the restarted data -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix.Restart

variable {n : ℕ} {M : ℝ} {P : PDF (Config n)}

structure Prepared (P : PDF (Config n)) (M : ℝ) (Q : ℕ → PDF (Config n)) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (Q j).val
  sandwich : ∀ j, Sandwich (Q j)
  bounded : ∀ j x, Q j x ≤ cap n M
  weak : WeakTests Q atTop P
  moment : ∀ j, Integrable energy (Q j).prob
  moment_limit : Tendsto (fun j => ∫ x, energy x ∂(Q j).prob) atTop (𝓝 (∫ x, energy x ∂P.prob))
  entropy_limit : Tendsto (fun j => (Q j).entropy) atTop (𝓝 P.entropy)

theorem entropy_bound {x : Config n} {u D : ℝ} (p : 0 ≤ u) (e : 1 ≤ M)
    (b : u ≤ M) (d : u * scale x ≤ D) :
    ‖u * log u‖ ≤ (log M + 1) * D + exp (-energy x) := by
  have q := log_weight_le u (exp (-energy x)) p (exp_pos _)
  rw [log_exp] at q
  have h := (le_mul_of_one_le_right p (scale_one x)).trans d
  have r := mul_le_mul_of_nonneg_left h (log_nonneg e)
  have z := mul_nonneg p (log_nonneg e)
  have l := exp_pos (-energy x)
  unfold scale at d
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨by linarith,?_⟩
  rcases p.eq_or_lt with y|y
  · rw [← y,zero_mul]
    linarith
  linarith [mul_le_mul_of_nonneg_left (log_le_log y b) p]

theorem prepare (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ Q, Prepared P M Q := by
  obtain ⟨Q,D,d,h,r⟩ := dominated ip m b
  have c := (cap_ge n m).1
  have i (j) : AEStronglyMeasurable (fun x => Q j x * energy x) volume :=
    ((Q j).meas.mul energy_cont.measurable).aestronglyMeasurable
  have a (j) : ∀ᵐ x, ‖Q j x * energy x‖ ≤ D x := by
    filter_upwards [r] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg ((Q j).nonneg x) (energy_nn x))]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      ((Q j).nonneg x)).trans (hx.1 j)
  refine ⟨Q,fun j => (h j).1,fun j => (h j).2.1,fun j => (h j).2.2,?_,
    fun j => (Q j).expect_int.mpr (d.mono' (i j) (a j)),?_,?_⟩
  · apply weak_of_lOne
    unfold lOne
    rw [← integral_zero (Config n) ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun j => ((Q j).int.sub P.int).abs.1)
      (d.add P.int) (fun j => ?_) ?_
    · filter_upwards [r] with x hx
      simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg ((Q j).nonneg x),abs_of_nonneg (P.nonneg x)]
      exact add_le_add ((le_mul_of_one_le_right ((Q j).nonneg x) (scale_one x)).trans
        (hx.1 j)) le_rfl
    filter_upwards [r] with x hx
    simpa only [Pi.sub_apply,sub_self,abs_zero] using (hx.2.sub_const (P x)).abs
  · simp only [PDF.expect]
    exact tendsto_integral_of_dominated_convergence D i d a
      (r.mono fun x hx => hx.2.mul_const (energy x))
  exact tendsto_integral_of_dominated_convergence _
    (fun j => ((Q j).meas.mul (Q j).meas.log).aestronglyMeasurable)
    ((d.const_mul (log (cap n M)+1)).add (Barrier.energy_gaussian n))
    (fun j => r.mono fun x hx => entropy_bound ((Q j).nonneg x) c ((h j).2.2 x) (hx.1 j))
    (r.mono fun _ hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx.2)

end KacLandau.Appendix.Restart
end

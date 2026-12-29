import KacLandau.EntropyBalanceGaussian

/-!
# From a Gaussian sandwich at time zero to the classical entropy balance

These are the initial data supplied by the normalized perturbation in
Appendix A. Their Gaussian bounds supply positivity and the finite second
moment required by the entropy argument.
-/

noncomputable section
open Set Filter MeasureTheory Finset Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)} {Q : PDF Velocity}

theorem product_gaussian (C : ℝ) (x : Config n) :
    (∏ i, C * Equilibrium.law (x i)) =
      gaussian ((C * Equilibrium.mass⁻¹ * exp (-(1/2)))^n) 1 x := by
  have p (v : Velocity) : C * Equilibrium.law v =
      C * Equilibrium.mass⁻¹ * exp (-(1/2)) * exp (-(kinetic v / 2)) := by
    change C * (Equilibrium.mass⁻¹ * exp (-(1/2 * size v))) = _
    rw [size,show -((1:ℝ)/2 * (1 + kinetic v)) = -(1/2) + -(kinetic v / 2) by ring,exp_add]
    ring
  simp only [p,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,
    sum_neg_distrib,← sum_div,gaussian,log_one,mul_zero,zero_sub,mul_one,mul_pow,energy,KacLandau.total]

theorem initial_gaussian (h : Appendix.GaussianBounds Q) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : Config n,
      gaussian c 1 x ≤ Q.tensor n x ∧ Q.tensor n x ≤ gaussian C 1 x := by
  obtain ⟨c,C,q,a⟩ := h
  have u := Equilibrium.mass_pos
  refine ⟨(c * Equilibrium.mass⁻¹ * exp (-(1/2)))^n,
    (C * Equilibrium.mass⁻¹ * exp (-(1/2)))^n,by positivity,fun x => ?_⟩
  rw [← product_gaussian,← product_gaussian,PDF.tensor_apply]
  exact ⟨prod_le_prod (fun _ _ => mul_nonneg q.le (Equilibrium.law.nonneg _))
    (fun i _ => (a (x i)).1),prod_le_prod (fun _ _ => Q.nonneg _) (fun i _ => (a (x i)).2)⟩

theorem initial_energy (h : Appendix.GaussianBounds Q) (n : ℕ) :
    Integrable energy (Q.tensor n).prob := by
  obtain ⟨_,C,_,b⟩ := initial_gaussian h n
  apply (Q.tensor n).expect_int.mpr
  have k := (PDF.tensor_exp (gaussian_int (1/4) (by norm_num)) le_rfl n).1
  refine (k.const_mul (4*|C|)).mono_nonneg
    ((Q.tensor n).meas.mul energy_cont.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg ((Q.tensor n).nonneg _) (energy_nn x)) ?_
  refine ae_of_all _ fun x => ?_
  have v : Q.tensor n x ≤ |C| * exp (-(energy x / 2)) := by
    refine (b x).2.trans ?_
    simp only [gaussian,log_one,mul_zero,zero_sub,mul_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le
  have w : energy x ≤ 4 * exp (energy x / 4) := by linarith [add_one_le_exp (energy x / 4)]
  refine (mul_le_mul v w (energy_nn _) (by positivity)).trans_eq ?_
  change _ = 4 * |C| * exp (-(1 / 4 * energy x))
  rw [show -(1 / 4 * energy x) = -(energy x/2) + energy x/4 by ring,exp_add]
  ring

theorem gaussian_sandwich (a : ClassicalSolution γ ε χ T (fun t => (F t).val))
    (c : Cut χ) (he : 0 < ε) (h : Appendix.GaussianBounds Q) (e : F 0 = Q.tensor n) :
    ∃ b B : ℝ, 0 < b ∧ ∀ s ∈ Icc 0 T, ∀ x,
      gaussian b (1 + 2*ε*s) x ≤ F s x ∧ F s x ≤ gaussian B (1 + 2*ε*s) x := by
  obtain ⟨b,B,p,r⟩ := initial_gaussian h n
  have y (s) := (c.unit s).1
  refine ⟨b,B,p,fun s hs x => ⟨?_,?_⟩⟩
  · exact (gaussian_solution γ b T χ he.le).comparison a he.le y
      (fun z => by simpa [e] using (r z).1) hs x
  exact a.comparison (gaussian_solution γ B T χ he.le) he.le y
    (fun z => by simpa [e] using (r z).2) hs x

theorem Flow.of_gaussian (a : ClassicalSolution γ ε χ T (fun t => (F t).val))
    (c : Cut χ) (he : 0 < ε) (h : Appendix.GaussianBounds Q) (e : F 0 = Q.tensor n)
    (d : ContinuousOn (fun z : ℝ × Config n =>
      regularized γ ε χ n (F z.1).val z.2) (Icc 0 T ×ˢ univ)) : Flow γ ε χ T F := by
  obtain ⟨b,_,p,r⟩ := gaussian_sandwich a c he h e
  exact ⟨c,he,a,d,fun s hs x => (mul_pos p (exp_pos _)).trans_le (r s hs x).1,
    e.symm ▸ initial_energy h n⟩

theorem gaussian_balance (a : ClassicalSolution γ ε χ T (fun t => (F t).val))
    (c : Cut χ) (he : 0 < ε) (h : Appendix.GaussianBounds Q) (e : F 0 = Q.tensor n)
    (d : ContinuousOn (fun z : ℝ × Config n =>
      regularized γ ε χ n (F z.1).val z.2) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => production γ ε χ (F s)) (Ioc 0 t) ∧
    IntegrableOn (fun s => heat (F s)) (Ioc 0 t) ∧
    (F 0).entropy = (F t).entropy + (∫ s in Ioc 0 t, production γ ε χ (F s)) +
      ε * (∫ s in Ioc 0 t, heat (F s)) := by
  have f := Flow.of_gaussian a c he h e d
  exact ⟨f.finite ht,f.heat_finite ht,f.balance ht⟩

end KacLandau.Barrier.Entropy
end

import KacLandau.SDEInvariants
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Appendix A. Collision invariants of arbitrary weak solutions

A smooth bounded collision invariant can be tested after multiplying by
energy cutoffs. Characteristic functions then identify the law of every
smooth Banach-valued invariant. This argument needs neither uniqueness of
the weak solution nor a stochastic representation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.IntegratedWeak
open SDE

variable {n : ℕ} {γ T t : ℝ} {P : PDF (Config n)} {F : ℝ → PDF (Config n)}

private theorem cut_limit (Q : PDF (Config n)) {φ : Config n → ℝ}
    (d : Continuous φ) (b : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun k => ∫ x, shellCut k x * φ x ∂Q.prob) atTop (𝓝 (∫ x, φ x ∂Q.prob)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k =>
    ((shellCut_smooth k).continuous.mul d).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shellCut_nn _ _)]
    exact (mul_le_of_le_one_right (shellCut_nn _ _) (b _)).trans (shellCut_le _ _)
  obtain ⟨k,hk⟩ := exists_nat_gt (energy x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  have e : shellCut m x = 1 := by
    apply (shellBump m).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    exact (hk.le.trans (Nat.cast_le.mpr hm)).trans (le_add_of_nonneg_right zero_le_one)
  rw [e,one_mul]

theorem invariant_test (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ)
    (a : Invariant φ) (b : ∀ x, |φ x| ≤ 1) :
    (∫ x, φ x ∂(F t).prob) = ∫ x, φ x ∂P.prob := by
  refine tendsto_nhds_unique (cut_limit (F t) d.continuous b)
    ((cut_limit P d.continuous b).congr fun k => ?_)
  have u : Invariant (shellCut k : Config n → ℝ) := fun l s x => shellCut_hit k l x s
  have e (x) : landauMaster γ n (shellCut k * φ) x = 0 := by
    rw [← generator_eq_master]
    exact (u.mul a).generator_zero ((shellCut_smooth k).mul d) _ _
  erw [(h.equation (shellCut k * φ) ((shellCut_smooth k).mul d) (shellCut_support k).mul_right).2 t ht]
  simp only [e,integral_zero,add_zero,Pi.mul_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Every smooth collision invariant has its initial distribution. The
invariant itself can be unbounded and need not have any moments. -/
theorem invariant_law (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) {J : Config n → E} (d : ContDiff ℝ 2 J)
    (a : ∀ l s x, J (hit l s x) = J x) :
    (F t).prob.map J = P.prob.map J := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let U (x : Config n) := Complex.exp ((L (J x) : ℂ) * Complex.I)
  have c : Continuous U := by unfold U; fun_prop
  have i (Q : PDF (Config n)) : Integrable U Q.prob :=
    (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have r (Q : PDF (Config n)) : charFunDual (Q.prob.map J) L = ∫ x, U x ∂Q.prob := by
    rw [charFunDual_apply, integral_map d.continuous.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  have v : ContDiff ℝ 2 (fun x => L (J x)) := L.contDiff.comp d
  rw [r,r]
  apply Complex.ext
  · rw [← Complex.reCLM_apply,← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (i _),← Complex.reCLM.integral_comp_comm (i _)]
    simp only [U,Complex.reCLM_apply,Complex.exp_ofReal_mul_I_re]
    exact h.invariant_test ht v.cos (fun l s x => by simp only [a]) fun _ => Real.abs_cos_le_one _
  · rw [← Complex.imCLM_apply,← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (i _),← Complex.imCLM.integral_comp_comm (i _)]
    simp only [U,Complex.imCLM_apply,Complex.exp_ofReal_mul_I_im]
    exact h.invariant_test ht v.sin (fun l s x => by simp only [a]) fun _ => Real.abs_sin_le_one _

theorem invariant_mean (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) {J : Config n → E} (d : ContDiff ℝ 2 J)
    (a : ∀ l s x, J (hit l s x) = J x) (i : Integrable J P.prob) :
    Integrable J (F t).prob ∧ (∫ x, J x ∂(F t).prob) = ∫ x, J x ∂P.prob := by
  have q := h.invariant_law ht d a
  have r (Q : PDF (Config n)) : Integrable id (Q.prob.map J) ↔ Integrable J Q.prob :=
    integrable_map_measure aestronglyMeasurable_id d.continuous.measurable.aemeasurable
  have v (Q : PDF (Config n)) : (∫ x, x ∂Q.prob.map J) = ∫ x, J x ∂Q.prob :=
    integral_map d.continuous.measurable.aemeasurable aestronglyMeasurable_id
  constructor
  · rw [← r,q,r]
    exact i
  rw [← v,← v P,q]

theorem momentum_contDiff : ContDiff ℝ 2 (momentum : Config n → Velocity) := by
  unfold momentum
  fun_prop

/-- The joint distribution of total momentum and energy is constant for
every integrated weak solution, without any moment hypotheses. -/
theorem momentum_energy_law (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) :
    (F t).prob.map (fun x => (momentum x,energy x)) =
      P.prob.map (fun x => (momentum x,energy x)) := by
  refine h.invariant_law ht
    (momentum_contDiff.prodMk (energy_smooth.of_le (by norm_cast))) ?_
  intro l s x
  simp only [momentum_hit,scale_hit_energy]

theorem momentum_law (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) : (F t).prob.map momentum = P.prob.map momentum :=
  h.invariant_law ht momentum_contDiff momentum_hit

theorem energy_law (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) : (F t).prob.map energy = P.prob.map energy :=
  h.invariant_law ht (energy_smooth.of_le (by norm_cast)) (fun l s x => scale_hit_energy l x s)

theorem momentum_mean (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) (i : Integrable momentum P.prob) :
    Integrable momentum (F t).prob ∧
    (∫ x, momentum x ∂(F t).prob) = ∫ x, momentum x ∂P.prob :=
  h.invariant_mean ht momentum_contDiff momentum_hit i

theorem momentum_int_of_energy (i : Integrable energy P.prob) : Integrable momentum P.prob := by
  unfold momentum
  refine integrable_finsetSum _ fun j _ => ?_
  refine ((integrable_const (1:ℝ)).add i).mono'
    (measurable_pi_apply j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖x j‖ ≤ 1 + energy x
  have b : ‖x j‖^2 ≤ energy x := single_energy x j
  nlinarith [sq_nonneg (‖x j‖ - 1)]

/-- The finite-energy assumption on the initial law suffices for the
vector momentum and scalar energy identities at every time. -/
theorem momentum_energy (h : IntegratedWeak (landauMaster γ n) T P F)
    (ht : t ∈ Icc 0 T) (i : Integrable energy P.prob) :
    Integrable momentum (F t).prob ∧ Integrable energy (F t).prob ∧
    (∫ x, momentum x ∂(F t).prob) = (∫ x, momentum x ∂P.prob) ∧
    (∫ x, energy x ∂(F t).prob) = ∫ x, energy x ∂P.prob := by
  obtain ⟨mi,me⟩ := h.momentum_mean ht (momentum_int_of_energy i)
  obtain ⟨ei,ee⟩ := h.invariant_mean ht (energy_smooth.of_le (by norm_cast))
    (fun l s x => scale_hit_energy l x s) i
  exact ⟨mi,ei,me,ee⟩

/-- For the product initial law the two means are n times the
one-particle means. Zero initial momentum is optional. -/
theorem product_momentum_energy {f : PDF Velocity}
    (h : IntegratedWeak (landauMaster γ n) T (f.tensor n) F)
    (ht : t ∈ Icc 0 T) (e : NormalEnergy f) :
    Integrable momentum (F t).prob ∧ Integrable energy (F t).prob ∧
    (∫ x, momentum x ∂(F t).prob) = n • (∫ v, v ∂f.prob) ∧
    (∫ x, energy x ∂(F t).prob) = 3 * n := by
  have p := e.tensor n
  obtain ⟨mi,ei,me,ee⟩ := h.momentum_energy ht p.energy_int
  refine ⟨mi,ei,me.trans ?_,ee.trans p.energy_eq⟩
  have i : Integrable (fun v => v) f.prob := by
    refine ((integrable_const (1:ℝ)).add e.int).mono' aestronglyMeasurable_id
      (ae_of_all _ fun v => ?_)
    change ‖v‖ ≤ 1 + ‖v‖^2
    nlinarith [sq_nonneg (‖v‖-1)]
  have a (j : Fin n) : Integrable (fun x => x j) (law n f.prob) :=
    (mp_eval f.prob j).integrable_comp_of_integrable i
  have r (j : Fin n) : (∫ x, x j ∂law n f.prob) = ∫ v, v ∂f.prob := by
    have m := mp_eval f.prob j
    have k := integral_map (μ := iid (Fin n) f.prob) m.measurable.aemeasurable aestronglyMeasurable_id
    rw [m.map_eq] at k
    exact k.symm
  unfold momentum
  rw [PDF.prob_tensor,integral_finsetSum _ (fun j _ => a j)]
  simp only [r,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem normal_system {f : PDF Velocity}
    (h : IntegratedWeak (landauMaster γ n) T (f.tensor n) F)
    (ht : t ∈ Icc 0 T) (e : NormalEnergy f) (s : Exchangeable (F t).prob) :
    NormalSystem (F t) := by
  obtain ⟨_,i,_,a⟩ := h.product_momentum_energy ht e
  exact normal_of_exchangeable s i a

end KacLandau.IntegratedWeak
end

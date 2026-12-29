import KacLandau.SDEInvariants

/-!
# Pathwise conservation of mass-weighted momentum and kinetic energy

For each invariant, both terms in its stochastic expansion vanish. We
remove the compact support requirement with the energy cutoffs and use
path continuity to obtain a single event of probability one for all times.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.ItoExpansion

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {γ T t : ℝ}
  {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] (h : ItoExpansion γ T V W P)
  {φ : Config n → ℝ}

include h

theorem compact_conservation (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ)
    (a : Invariant φ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, φ (V t ω) = φ (V 0 ω) := by
  have b := h.formula _ d k t ht
  simp only [stochasticSum,compensated,a.integrand_zero d,a.generator_zero d,
    zero_mul,Finset.sum_const_zero,integral_zero,sub_zero,zero_sub,enorm_neg] at b
  have z : (∫⁻ ω, ‖φ (V t ω) - φ (V 0 ω)‖ₑ ∂P) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds b
  have y := ((h.test_integrable d k ht).sub
    (h.test_integrable d k (left_mem_Icc.mpr (ht.1.trans ht.2)))).aestronglyMeasurable
  have e := (lintegral_eq_zero_iff' y.enorm).mp z
  filter_upwards [e] with ω he
  exact sub_eq_zero.mp (enorm_eq_zero.mp he)

theorem conservation_at (d : ContDiff ℝ 2 φ) (a : Invariant φ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, φ (V t ω) = φ (V 0 ω) := by
  have y (k) : Invariant (shellCut k : Config n → ℝ) :=
    fun l s x => shellCut_hit k l x s
  have p (k) := h.compact_conservation (shellCut_smooth k) (shellCut_support k) (y k) ht
  have q (k) := h.compact_conservation ((shellCut_smooth k).mul d)
    (shellCut_support k).mul_right ((y k).mul a) ht
  filter_upwards [ae_all_iff.mpr p,ae_all_iff.mpr q] with ω r s
  obtain ⟨k,b⟩ := shellCut_one (V 0 ω)
  simpa only [Pi.mul_apply,r k,b,one_mul] using s k

theorem conservation (d : ContDiff ℝ 2 φ) (a : Invariant φ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, φ (V t ω) = φ (V 0 ω) := by
  obtain ⟨S,c,i,j⟩ := TopologicalSpace.exists_countable_dense_subset (Icc 0 T)
  have r : ∀ᵐ ω ∂P, ∀ t ∈ S, φ (V t ω) = φ (V 0 ω) :=
    (ae_ball_iff c).mpr fun _ e => h.conservation_at d a (i e)
  filter_upwards [h.paths,r] with ω v e
  have z : EqOn (fun t => φ (V t ω)) (fun _ => φ (V 0 ω)) S := fun _ ht => e _ ht
  exact fun _ ht => z.of_subset_closure (d.continuous.comp_continuousOn v)
    continuousOn_const i j ht

theorem momentum_energy :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      momentum (V t ω) = momentum (V 0 ω) ∧ energy (V t ω) = energy (V 0 ω) := by
  have e : Invariant (energy : Config n → ℝ) := fun _ _ _ => scale_hit_energy _ _ _
  have m (a : Axis) : Invariant (fun x : Config n => ⟪momentum x,basis a⟫) := by
    intro l s x
    simp only [momentum_hit]
  filter_upwards [h.conservation (energy_smooth.of_le (by norm_cast)) e,
    ae_all_iff.mpr fun a => h.conservation (momentum_smooth a) (m a)] with ω u v
  intro t ht
  refine ⟨PiLp.ext fun a => ?_,u _ ht⟩
  simpa only [inner_basis] using v a t ht

end KacLandau.SDE.ItoExpansion
end

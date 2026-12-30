import KacLandau.HardAmplification
import KacLandau.HardAngularThermal
import KacLandau.HardDivergence

/-! # Appendix A. Failure of Fisher monotonicity for the hard cutoff

The exponent is the Coulomb endpoint and the particle number is two.
The viscosity and cutoff radius coincide and remain fixed along each
trajectory. The initial law is a smooth positive tensor product. Its
one-particle factor may depend on the viscosity and on the target factor.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix
open Hard Barrier Parabolic.Interior

/-- The particular profile in the example satisfies all the radial
cutoff conditions of Appendix A, including bounds at every order. -/
theorem hard_cutoff_admissible :
    ContDiff ℝ ∞ cutoffProfile ∧ (∀ r, cutoffProfile r ∈ Icc 0 1) ∧
      (∀ r ≤ 1, cutoffProfile r = 0) ∧ (∀ r ≥ 2, cutoffProfile r = 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ r, |iteratedDeriv n cutoffProfile r| ≤ C := by
  refine ⟨profile_smooth,profile_truncation.unit,profile_zero,profile_truncation.far,?_⟩
  have k : HasCompactSupport (deriv cutoffProfile) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2))
    intro r hr
    rcases lt_or_ge r 1 with a|a
    · exact profile_deriv_lt a
    exact profile_deriv_gt (lt_of_not_ge fun u => hr ⟨a,u⟩)
  have l (n : ℕ) : HasCompactSupport (iteratedDeriv n (deriv cutoffProfile)) := by
    induction n with
    | zero => rwa [iteratedDeriv_zero]
    | succ n h => rw [iteratedDeriv_succ]; exact h.deriv
  rintro (_|n)
  · refine ⟨1,fun r => ?_⟩
    rw [iteratedDeriv_zero,abs_of_nonneg (profile_truncation.unit r).1]
    exact (profile_truncation.unit r).2
  rw [iteratedDeriv_succ']
  exact (l n).exists_bound_of_continuous
    (profile_deriv_smooth.continuous_iteratedDeriv n (by simp))

/-- Fix the desired amplification before taking the viscosity sufficiently
small. Both Fisher values are finite and the later time is below ε. -/
theorem hard_cutoff_amplification {D : ℝ} (p : 0 < D) :
    ∃ δ > 0, ∀ ε ∈ Ioo (0:ℝ) δ, ∃ (Q : PDF Velocity) (F : ℝ → PDF (Config 2)),
      ContDiff ℝ ∞ Q.val ∧ GaussianBounds Q ∧ NormalEnergy Q ∧
      (∫ v : Velocity, v ∂Q.prob) = 0 ∧ (∀ γ, FiniteFisher γ Q ∧ HighMoment γ Q) ∧
      F 0 = Q.tensor 2 ∧ Enhanced (-3) ε cutoffProfile (fun t => (F t).val) ∧
      (∀ T > 0, IntegratedWeak (regularized (-3) ε cutoffProfile 2) T (Q.tensor 2) F) ∧
      (∀ t ≥ 0, Exchangeable (F t).prob) ∧ (∀ t ≥ 0, ∀ x, 0 < F t x) ∧
      (F 0).jointFisher < ⊤ ∧ ∃ t ∈ Ioo 0 ε,
        ENNReal.ofReal D * (F 0).jointFisher < (F t).jointFisher ∧ (F t).jointFisher < ⊤ := by
  obtain ⟨δ,hδ,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (scaled_growth p)
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  obtain ⟨Q,F,d,g,N,Z,f,a,i,w,t,ht,j⟩ := u hε
  obtain ⟨e,b,_⟩ := HardScale.physical_bounds hε.1 d g a i
  have m : Integrable energy (F 0).prob := by rw [i]; exact Entropy.initial_energy g 2
  obtain ⟨r,hr,y,z⟩ := finite_before a hε.1 m b ht.1 j
  refine ⟨Q,F,d,g,N,Z,fun γ => ⟨f γ,HardScale.gaussian_high g γ⟩,i,a,w,e,b,?_,
    r,⟨hr.1,hr.2.trans ht.2⟩,y,lt_top_iff_ne_top.mpr z⟩
  obtain ⟨s,l⟩ := f 0
  rw [i,l.tensor_jointFisher]
  exact ENNReal.ofReal_lt_top

private theorem finite_integral {P : PDF (Config 2)} (d : ContDiff ℝ ∞ P.val)
    (b : ∀ x, 0 < P x) (f : P.jointFisher < ⊤) :
    Integrable (JointFisher.density P) ∧
      P.jointFisher.toReal = ∫ x, JointFisher.density P x := by
  have v : Continuous (JointFisher.density P) := continuous_finsetSum _ fun i _ =>
    ((JointFisher.partial_cont (d.of_le (by simp)) i).pow 2).div d.continuous fun x => (b x).ne'
  have n := ae_of_all (volume : Measure (Config 2)) (JointFisher.density_nn P)
  rw [PDF.jointFisher_eq_lintegral (d.of_le (by simp))] at f ⊢
  exact ⟨⟨v.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal n).mpr f⟩,
    (integral_eq_lintegral_of_nonneg_ae n v.aestronglyMeasurable).symm⟩

/-- The strict inequality holds for the ordinary integrals of the full
Cartesian Fisher densities of the very same classical solution. -/
theorem hard_cutoff_counterexample :
    ∃ δ > 0, ∀ ε ∈ Ioo (0:ℝ) δ, ∃ (Q : PDF Velocity) (F : ℝ → PDF (Config 2)),
      ContDiff ℝ ∞ Q.val ∧ GaussianBounds Q ∧ NormalEnergy Q ∧
      (∫ v : Velocity, v ∂Q.prob) = 0 ∧ FiniteFisher (-3) Q ∧ HighMoment (-3) Q ∧
      F 0 = Q.tensor 2 ∧ (∀ T, ClassicalSolution (-3) ε cutoffProfile T (fun t => (F t).val)) ∧
      (∀ t ≥ 0, Exchangeable (F t).prob) ∧ (∀ t ≥ 0, ∀ x, 0 < F t x) ∧
      (∀ t > 0, ∀ x, HasDerivAt (fun r => F r x)
        (divergenceForm (-3) ε 2 (F t).val x) t) ∧
      (¬ AntitoneOn (fun t => (F t).jointFisher) (Icc 0 ε)) ∧
      ∃ t ∈ Ioo 0 ε, Integrable (JointFisher.density (F 0)) ∧
        Integrable (JointFisher.density (F t)) ∧
        (∫ x, JointFisher.density (F 0) x) < ∫ x, JointFisher.density (F t) x := by
  obtain ⟨δ,p,u⟩ := hard_cutoff_amplification zero_lt_one
  refine ⟨δ,p,fun ε hε => ?_⟩
  obtain ⟨Q,F,d,g,N,Z,m,i,a,_,e,b,h,t,ht,j,k⟩ := u ε hε
  rw [ENNReal.ofReal_one,one_mul] at j
  obtain ⟨u₀,w₀⟩ := finite_integral (a.smooth 0 le_rfl) (b 0 le_rfl) h
  obtain ⟨u₁,w₁⟩ := finite_integral (a.smooth t ht.1.le) (b t ht.1.le) k
  refine ⟨Q,F,d,g,N,Z,(m _).1,(m _).2,i,a.classical,e,b,?_,?_,t,ht,u₀,u₁,?_⟩
  · intro r hr x
    rw [divergence_eq _ hε.1 ((a.smooth r hr.le).of_le (by simp))]
    exact (a.classical r).equation r (right_mem_Ioc.mpr hr) x
  · exact fun z => j.not_ge (z (left_mem_Icc.mpr hε.1.le) (Ioo_subset_Icc_self ht) ht.1.le)
  rw [← w₀,← w₁]
  exact (ENNReal.toReal_lt_toReal h.ne k.ne).mpr j

/-- A single exponent in the proposed interval refutes the full-range
claim even with two particles and smooth positive product data. -/
theorem not_hard_cutoff_antitone :
    ¬ (∀ γ ∈ Icc (-3:ℝ) 1, ∀ ε > (0:ℝ), ∀ (Q : PDF Velocity) (F : ℝ → PDF (Config 2)),
      ContDiff ℝ ∞ Q.val → GaussianBounds Q → NormalEnergy Q →
      (∫ v : Velocity, v ∂Q.prob) = 0 → FiniteFisher γ Q → HighMoment γ Q →
      F 0 = Q.tensor 2 → (∀ T, ClassicalSolution γ ε cutoffProfile T (fun t => (F t).val)) →
      (∀ t ≥ 0, Exchangeable (F t).prob) → (∀ t ≥ 0, ∀ x, 0 < F t x) →
      (∀ t > 0, ∀ x, HasDerivAt (fun r => F r x)
        (divergenceForm γ ε 2 (F t).val x) t) →
      AntitoneOn (fun t => (F t).jointFisher) (Icc 0 ε)) := by
  intro h
  obtain ⟨δ,p,u⟩ := hard_cutoff_counterexample
  obtain ⟨ε,hε⟩ := exists_between p
  obtain ⟨Q,F,d,g,N,Z,b,m,i,a,e,y,w,v,_⟩ := u ε hε
  exact v (h (-3) ⟨le_rfl,by norm_num⟩ ε hε.1 Q F d g N Z b m i a e y w)

end KacLandau.Appendix
end

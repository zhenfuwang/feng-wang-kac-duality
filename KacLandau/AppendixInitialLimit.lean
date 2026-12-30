import KacLandau.AppendixInitial
import KacLandau.BarrierAppendix
import KacLandau.ViscosityLimit

/-!
# Appendix A. From the corrected factorized data to a weak solution

Classical solvability of the positive-viscosity problems is the input.
The mass, sign, uniform cap and compactness of their laws follow from
the preceding results. The initial data need only be bounded almost
everywhere.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier

variable {n : ℕ} {γ T M : ℝ} {χ : ℝ → ℝ}

theorem initialCap_pos (m : 0 ≤ M) : 0 < initialCap M := by
  unfold initialCap
  linarith [Equilibrium.cap_one]

theorem regularized_law_of_size {F : ℝ → Config n → ℝ} {R : PDF (Config n)}
    {ε : ℝ} (he : ε ∈ Ioc 0 1) (a : ClassicalSolution γ ε χ T F)
    (cut : Truncation χ) (c : Continuous χ) (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (init : F 0 = R.val)
    (b : ∀ x, R x ≤ M)
    (rhs : ContinuousOn (fun u : ℝ × Config n =>
      regularized γ ε χ n (F u.1) u.2) (Icc 0 T ×ˢ univ)) :
    ∃ U : ℝ → PDF (Config n), IntegratedWeak (regularized γ ε χ n) T R U ∧
      (∀ t ∈ Icc 0 T, (U t).val = F t) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x, U t x ≤ M) := by
  have start : Integrable (F 0) := init.symm ▸ R.int
  have q (x) : F 0 x ∈ Icc 0 M := by rw [init]; exact ⟨R.nonneg x,b x⟩
  have r {s} (hs : s ∈ Icc 0 T) := proposition_A_1 a he.1 (fun r => (cut.unit r).1) c z rhs start q hs
  have u (t) : ∃ D : PDF (Config n), t ∈ Icc 0 T → D.val = F t := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨d,i,e⟩ := r ht
      have l : Continuous (F t) := a.cont.comp_continuous
        (f := fun x => (t,x)) (by fun_prop) (fun x => ⟨ht,mem_univ _⟩)
      simp only [abs_of_nonneg (d _).1,abs_of_nonneg (R.nonneg _),init,R.mass] at e
      exact ⟨⟨F t,l.measurable,fun x => (d x).1,i,e⟩,fun _ => rfl⟩
    exact ⟨R,fun f => (ht f).elim⟩
  choose U hu using u
  have bound (t) (ht : t ∈ Icc 0 T) : ∀ᵐ x, U t x ≤ M := by
    rw [hu t ht]
    exact ae_of_all _ fun x => ((r ht).1 x).2
  refine ⟨U,⟨?_,⟨M,(ae_restrict_mem measurableSet_Icc).mono bound⟩,?_⟩,hu,bound⟩
  · unfold PDF.prob
    rw [hu 0 (left_mem_Icc.mpr p),init]
  intro φ d k
  let g := regularized γ ε χ n φ
  obtain ⟨_,_,w⟩ := test_majorant_of_range (ε := fun _ => ε) (fun _ => he) cut lo hi d k
  have i : Integrable g := (w 0).1
  have e (s) (hs : s ∈ Icc 0 T) :
      (∫ x, g x ∂(U s).prob) = ∫ x, g x * F s x := by
    rw [PDF.expect,hu s hs]
    simp_rw [mul_comm (F s _)]
  constructor
  · have l : ContinuousOn (fun s => ∫ x, g x * F s x) (Icc 0 T) := by
      intro t ht
      refine tendsto_integral_filter_of_dominated_convergence _
        (F := fun s x => g x * F s x) ?_ ?_ (i.norm.mul_const M) ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [← hu s hs]
        exact i.1.mul (U s).meas.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with s hs
        refine ae_of_all _ fun x => ?_
        rw [norm_mul,Real.norm_of_nonneg ((r hs).1 x).1]
        exact mul_le_mul_of_nonneg_left ((r hs).1 x).2 (norm_nonneg _)
      exact ae_of_all _ fun x => ((a.cont.comp' (f := fun s => (s,x))
        (by fun_prop) (fun _ hs => ⟨hs,mem_univ _⟩)) t ht).const_mul _
    exact (l.congr e).integrableOn_Icc
  intro t ht
  have y := a.weak (rate_cont γ he.1 c z) rhs φ d k t ht
  have v : (∫ s in Ioc 0 t, ∫ x, g x ∂(U s).prob) = ∫ s in Ioc 0 t, ∫ x, g x * F s x :=
    setIntegral_congr_fun measurableSet_Ioc (fun s hs => e s ⟨hs.1.le,hs.2.trans ht.2⟩)
  rw [v,PDF.expect,PDF.expect,hu _ ht,← init]
  simp_rw [mul_comm (F t _),mul_comm (F 0 _)]
  exact sub_eq_iff_eq_add'.mp y

theorem regularized_law {F : ℝ → Config n → ℝ} {R : PDF (Config n)}
    {j : ℕ} (a : ClassicalSolution γ (radius j) χ T F)
    (cut : Truncation χ) (c : Continuous χ) (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (init : F 0 = R.val)
    (b : ∀ x, R x ≤ M)
    (rhs : ContinuousOn (fun u : ℝ × Config n =>
      regularized γ (radius j) χ n (F u.1) u.2) (Icc 0 T ×ˢ univ)) :
    ∃ U : ℝ → PDF (Config n), IntegratedWeak (regularized γ (radius j) χ n) T R U ∧
      (∀ t ∈ Icc 0 T, (U t).val = F t) ∧ (∀ t ∈ Icc 0 T, ∀ᵐ x, U t x ≤ M) :=
  regularized_law_of_size (radius_sizes.range j) a cut c z lo hi p init b rhs

/-- Limit of a family of bounded classical regularizations. In particular
the hypotheses do not require any sign, mass, or uniform-in-j estimate
on the positive-time approximants. -/
theorem InitialApproximation.limit {P : PDF Velocity} {Q : ℕ → PDF Velocity}
    (h : InitialApproximation P M Q) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M)
    (cut : Truncation χ) (c : Continuous χ) (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T)
    (F : ℕ → ℝ → Config n → ℝ) (a : ∀ j, ClassicalSolution γ (radius j) χ T (F j))
    (init : ∀ j, F j 0 = ((Q j).tensor n).val)
    (rhs : ∀ j, ContinuousOn (fun u : ℝ × Config n =>
      regularized γ (radius j) χ n (F j u.1) u.2) (Icc 0 T ×ˢ univ)) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, F j t x * φ x)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  choose U w y v using fun j => regularized_law (a j) cut c z lo hi p (init j)
    (h.tensor_cap j n) (rhs j)
  have r : Approximation γ χ T (fun j => (Q j).tensor n) U := w
  have l : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  have k := pdf_tensor_cap (b.mono fun _ e => e.trans l) n
  have t := pow_pos (initialCap_pos m) n
  obtain ⟨G,g,f⟩ := r.exists_limit cut lo hi (h.tensor_weak n) t k v
  refine ⟨G,g,?_⟩
  intro φ i
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (f φ i) ε he] with j hj
  intro s hs
  have q := hj s hs
  rw [PDF.expect (U j s),y j s hs] at q
  exact q

/-- A concrete smooth truncation, zero up to 1 and one from 2 onwards. -/
def cutoffProfile (r : ℝ) := Real.smoothTransition (r-1)

theorem profile_smooth : ContDiff ℝ ∞ cutoffProfile := by
  unfold cutoffProfile
  fun_prop

theorem profile_zero (r : ℝ) (hr : r ≤ 1) : cutoffProfile r = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)

theorem profile_truncation : Truncation cutoffProfile :=
  ⟨profile_smooth.continuous.measurable,
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    fun _ h => Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- The classical parabolic existence input in Appendix A. It is needed
only for smooth positive data with two-sided Gaussian bounds and strictly
positive viscosity. No uniqueness assumption is made here. -/
def ClassicalSolvability (γ T : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : PDF (Config n), ContDiff ℝ ∞ R.val →
    (∃ c C : ℝ, 0 < c ∧ ∀ x, c * Equilibrium.law.tensor n x ≤ R x ∧
      R x ≤ C * Equilibrium.law.tensor n x) →
    ∃ F : ℝ → Config n → ℝ, ClassicalSolution γ ε cutoffProfile T F ∧
      F 0 = R.val ∧ ContinuousOn (fun u : ℝ × Config n =>
        regularized γ ε cutoffProfile n (F u.1) u.2) (Icc 0 T ×ˢ univ)

/-- The regularization proof of existence, conditional on classical
solvability for the nonsingular operators. -/
theorem weak_from_classical (sol : ClassicalSolvability γ T n) (lo : -3 ≤ γ)
    (hi : γ ≤ 1) (p : 0 ≤ T) (P : PDF Velocity) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T (P.tensor n) G := by
  obtain ⟨Q,h,_⟩ := initial_regularization P m b
  choose F a init rhs using fun j => sol (radius j) (radius_pos j) ((Q j).tensor n)
    (h.tensor_smooth j n) (h.tensor_gaussian j n)
  obtain ⟨G,g,_⟩ := h.limit m b profile_truncation profile_smooth.continuous
    (fun r l _ => profile_zero r l) lo hi p F a init rhs
  exact ⟨G,g⟩

end KacLandau.Appendix
end

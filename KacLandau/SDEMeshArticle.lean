import KacLandau.SDEMeshSystem

/-! # Existence for the antisymmetric particle system of Section 1.2 -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace KacLandau
open SDE SDE.Driver SDE.Approx SDE.Driver.WienerIntegral

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
  {X : ℝ≥0 → Ω → Config n} {f₀ : PDF Velocity} {M T : ℝ}

omit [MeasurableSpace Ω] in
theorem SDE.Driver.netChange_lift (γ : ℝ) (X : ℝ≥0 → Ω → Config n)
    (i : Fin n) (a : Axis) (t : ℝ≥0) :
    netChange γ (liftPath X) i a t = particleGain γ X i a t := by
  funext q
  simp only [netChange,liftPath,particleGain,Real.toNNReal_coe,Real.toNNReal_zero]

/-- Weak existence for all potentials considered in the article, including
the Coulomb endpoint. The data are any bounded probability density and
its tensor powers. No martingale problem or stochastic integral hypothesis
is imposed on the data. -/
theorem Article.sde_exists (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ v, f₀ v ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n))
      (V : ℝ → Source n (Trajectory n) → Config n)
      (Y : Channel n → ℝ≥0 → Source n (Trajectory n) → ℝ)
      (Z : Fin n → Fin n → ℝ≥0 → Source n (Trajectory n) → Velocity)
      (ℱ : Filtration (Ω := Source n (Trajectory n)) ℝ≥0 inferInstance),
      ParticleSystem γ T M f₀ F V Y Z ℱ (source n (Q : Measure (Trajectory n))) := by
  obtain ⟨Q,F,X,m,A,I,L,Y,g,y,r,z,e,d,j,k⟩ := exists_brownian_process lo hi p b h n
  let μ := (Q : Measure (Trajectory n))
  refine ⟨Q,F,liftPath X,Y,pairArray Y,joint X m μ,?_,?_,g.exchangeable,g.cap,g.equation,k,
    fun q => (A.cont q.1).comp continuous_real_toNNReal,?_,?_,?_,d,
    (fun u => (d.future_path u).2),e.antisymmetric_brownian,
    (fun _ _ a => pair_upper a),?_,?_,?_⟩
  · rw [PDF.prob_tensor]
    unfold liftPath
    simpa only [Real.toNNReal_zero] using y
  · intro t
    unfold liftPath
    simpa only [Real.toNNReal_coe] using r t
  · intro t
    unfold liftPath
    simp only [Real.toNNReal_coe]
    exact (joint_particles X m μ t).stronglyMeasurable
  · intro q t
    simp only [liftPath,Real.toNNReal_zero]
    exact ⟨congrArg Prod.snd (z _ _),congrArg Prod.fst (z _ _)⟩
  · unfold liftPath
    simpa only [Real.toNNReal_zero] using j
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => path_terms A z i a
  · simp only [netChange_lift]
    exact e.integrals_cont
  intro i a t
  rw [netChange_lift]
  exact e.particles i a t

end KacLandau
end

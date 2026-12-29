import KacLandau.SDEParticle

/-!
# Stationary solutions of the stochastic equations

When all velocities agree the diagonal convention makes every coefficient
zero, including for Coulomb interactions. For one particle this gives an
unconditional construction with an arbitrary initial density.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace KacLandau.SDE

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem stationary (γ T : ℝ) (X : Ω → Config n) (m : Measurable X)
    (e : ∀ ω i j, X ω i = X ω j) (W : Channel n → ℝ≥0 → Ω → ℝ)
    (b : ∀ c, IsBrownianReal (W c) P)
    (i : iIndepFun (fun c ω t => W c t ω) P)
    (a : ∀ c s t, 0 ≤ s → s ≤ t → t ≤ T → IndepFun X (increment W c s t) P) :
    ItoExpansion γ T (fun _ => X) W P := by
  have z (ω) (i j) : X ω i - X ω j = 0 := sub_eq_zero.mpr (e ω i j)
  have u (φ : Config n → ℝ) (ω) : generator γ n φ (X ω) = 0 := by
    rw [generator_eq_master]
    simp [landauMaster,pairOp,z,contract,dot]
  have k (r) : column γ 0 r = 0 := PiLp.ext fun _ => sigma_zero _ _ _
  have v (φ : Config n → ℝ) (c : Channel n) (ω) : integrand γ φ c (X ω) = 0 := by
    simp [integrand,noise,z,k]
  refine ⟨b,i,a,ae_of_all _ fun _ => continuousOn_const,fun _ _ => m.aemeasurable,?_,?_,?_⟩
  · intro φ _ _ c s _
    simp [Function.comp_def,v]
  · intro φ _ _ t _
    simp [u]
  · intro φ _ _ t _
    simp [stochasticSum,compensated,u,v]

/-- A constant diagonal configuration with the independent Brownian
drivers constructed on the product space. -/
theorem stationary_diagonal (γ T : ℝ) (n : ℕ) (z : Velocity)
    {B : ℝ≥0 → Ω → ℝ} (b : IsBrownianReal B P) (m : ∀ t, Measurable (B t)) :
    ItoExpansion γ T (fun _ _ _ => z) (driver B) (productLaw n P) :=
  stationary γ T (fun _ _ => z) measurable_const (fun _ _ _ => rfl) _
    (driver_brownian b) (independent_paths m n P)
    (fun _ _ _ _ _ _ => indepFun_const_left _ _)

/-- There are no channels for a single particle. -/
theorem single_particle (γ T : ℝ) (Q : PDF (Config 1)) :
    ItoExpansion γ T (fun _ => id) (fun (_ : Channel 1) _ _ => 0) Q.prob := by
  have h (c : Channel 1) : False := by
    have r := (mem_edges c.1.val).mp c.1.property
    exact r.ne (Subsingleton.elim _ _)
  let _ : IsEmpty (Channel 1) := ⟨h⟩
  exact stationary γ T id measurable_id
    (fun _ i j => by rw [Subsingleton.elim i j]) _
    (fun c => (h c).elim) iIndepFun.of_subsingleton (fun c => (h c).elim)

theorem single_particle_master {γ T : ℝ} (l : -3 ≤ γ) (u : γ ≤ 1) (p : 0 ≤ T)
    (Q : PDF (Config 1)) {M : ℝ} (b : ∀ᵐ x, Q x ≤ M) :
    IntegratedWeak (landauMaster γ 1) T Q (fun _ => Q) :=
  (single_particle γ T Q).master_equation l u p (fun _ _ => HasLaw.id)
    HasLaw.id ⟨M,ae_of_all _ fun _ => b⟩

end KacLandau.SDE
end

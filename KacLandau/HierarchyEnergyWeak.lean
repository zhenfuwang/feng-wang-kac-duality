import KacLandau.HierarchyEnergyTesting

/-!
# Section 4. Uniqueness for regular variational solutions

The equation is tested against fixed, bounded, symmetric C¹ functions.
After spatial integration by parts the score correction in the third
line cancels the derivative of the weight in the second line. The
remaining transport term is written as its skew part plus half the
derivative of the weight. At the energy test the skew part vanishes.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {n : ℕ} {C : Levels}

def spatialGradient {n : ℕ} (u : Config n → ℝ) (i : Fin n) (x : Config n) : Vec :=
  fun j => dir (Pi.single i (basis j) : Config n) u x

def levelGradients (C : Levels) : Gradients := fun n t => spatialGradient (C n t)

/-- Spatial test class admitting the time slices of regular profiles. -/
structure BoundedSymmetric {n : ℕ} (ψ : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ψ
  symmetric : ∀ (σ : Perm n) x, ψ (x ∘ σ) = ψ x
  bounded : ∃ B : ℝ, ∀ x, ‖ψ x‖ ≤ B
  gradient : ∃ B : ℝ, ∀ i x j, ‖spatialGradient ψ i x j‖ ≤ B

def gradientPair (γ : ℝ) (μ : Measure Velocity) :
    {n : ℕ} → (Config n → ℝ) → (Config n → ℝ) → ℝ
  | 0, _, _ => 0
  | k+1, u, ψ =>
      ∑ i, ∫ z : (Velocity × Velocity) × Config k,
        form (diffusion γ (z.1.1 - z.1.2))
          (slotGradient (spatialGradient u) i z.1.1 z.2)
          (slotGradient (spatialGradient ψ) i z.1.1 z.2) -
        form (diffusion γ (z.1.1 - z.1.2))
          (slotGradient (spatialGradient u) i z.1.2 z.2)
          (slotGradient (spatialGradient ψ) i z.1.1 z.2)
        ∂(μ.prod μ).prod (law k μ)

/-- Ordered kernel with the solution in the first slot. -/
def samePair (μ : Measure Velocity) (V : Velocity × Velocity → ℝ) :
    {n : ℕ} → (Config n → ℝ) → (Config n → ℝ) → ℝ
  | 0, _, _ => 0
  | k+1, u, ψ => ∫ z, V z * (∫ x,
      u (prependVelocity z.1 x) * ψ (prependVelocity z.2 x) ∂law k μ) ∂μ.prod μ

def transportPair (γ : ℝ) (P : PDF Velocity) {n : ℕ} (u ψ : Config n → ℝ) :=
  ∑ i, ∫ x, u x * (form (aBar γ P.val (x i))
      (fun j => grad P.val (x i) j / P (x i)) (spatialGradient ψ i x) -
    dot (bBar γ P.val (x i)) (spatialGradient ψ i x)) ∂law n P.prob

/-- Rate of change of the pairing with ψ against the time-dependent
product law. -/
def weakRate (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)
    {n : ℕ} (u : Config n → ℝ) (v : Config (n+2) → ℝ) (ψ : Config n → ℝ) :=
  gradientPair γ P.prob u ψ + n * samePair P.prob (directedKernel γ P a) u ψ +
    √(((n:ℝ)+1)*(n+2)) * higherLevel P.prob (directedKernel γ P a) ψ v +
    (transportPair γ P ψ u - transportPair γ P u ψ + weightVariation P a u ψ) / 2

theorem test_cancellation (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)
    (u : Config n → ℝ) (v : Config (n+2) → ℝ) :
    2 * weakRate γ P a u v u - weightVariation P a u u =
      2 * production γ P.prob (directedKernel γ P a) u v (spatialGradient u) := by
  have g : gradientPair γ P.prob u u = gradientTerm γ P.prob (spatialGradient u) := by
    cases n <;> rfl
  have s : samePair P.prob (directedKernel γ P a) u u =
      sameLevel P.prob (directedKernel γ P a) u := by cases n <;> rfl
  rw [weakRate,production,g,s]
  ring

/-- We require differentiability of the squared norm at interior times
without prescribing its derivative. The equation uses fixed tests only. -/
structure VariationalSolution (γ T : ℝ) (f : Curve) (a : ScalarField) (C : Levels) : Prop where
  spatial : ∀ n, ∀ t ∈ Icc 0 T, MemLp (C n t) 2 (law n (f t).prob)
  tests : ∀ n, ∀ t ∈ Ioo 0 T, BoundedSymmetric (C n t)
  gradients : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    FiniteGradient γ (f t).prob (spatialGradient (C n t))
  continuous : ∀ n, ContinuousOn (levelEnergy f C n) (Icc 0 T)
  differentiable : ∀ n, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (levelEnergy f C n) t
  time : ∀ n, IntegrableOn (energyRate γ f a C (levelGradients C) n) (Icc 0 T)
  equation : ∀ n (ψ : Config n → ℝ), BoundedSymmetric ψ → ∀ t ∈ Ioo 0 T,
    HasDerivAt (testPair f C n ψ)
      (weakRate γ (f t) (a t) (C n t) (C (n+2) t) ψ) t

theorem VariationalSolution.derivative (v : VariationalSolution γ T f a C)
    (r : Regular f a) (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (levelEnergy f C n) (energyRate γ f a C (levelGradients C) n t) t := by
  obtain ⟨_,b⟩ := (v.tests n t ht).bounded
  have d := derivative_of_testPair r ht (v.spatial n) (v.tests n t ht).smooth.continuous.measurable
    b (v.differentiable n t ht) (v.equation n _ (v.tests n t ht) t ht)
  exact d.congr_deriv (test_cancellation _ _ _ _ _)

theorem VariationalSolution.balance (v : VariationalSolution γ T f a C) (r : Regular f a) :
    EnergyBalance γ T f a C (levelGradients C) := by
  refine ⟨v.spatial,v.gradients,v.time,?_⟩
  intro n t ht
  have i := (v.time n).mono_set (Icc_subset_Icc_right ht.2)
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((v.continuous n).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => v.derivative r n s ⟨hs.1,hs.2.trans_le ht.2⟩)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (i.mono_set Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_of_le ht.1] at j
  rw [j,add_sub_cancel]

/-- Lemma 4.5 in the regular variational class. The theorem for the larger
energy class is uniqueness_of_balance. -/
theorem uniqueness_of_variational (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (v : VariationalSolution γ T f a C)
    (bound : ∃ B : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C n t ≤ B)
    (terminal : ∀ n, C n T =ᵐ[law n (f T).prob] 0) :
    ∀ t ∈ Icc 0 T, ∀ n, C n t =ᵐ[law n (f t).prob] 0 :=
  uniqueness_of_balance h info moment p (v.balance (h.reference moment).toRegular) bound terminal

end KacLandau.Hierarchy
end

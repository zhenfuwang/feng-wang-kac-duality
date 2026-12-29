import KacLandau.SDEExamples

/-!
# Feng–Wang, §1.2. Kac's particle SDE and the forward equation

The input to the general implication is the Itô expansion of a continuous
process against independent scalar Brownian channels. The theorem proves
the ordered particle equations in probability, the integrated master
equation for the joint density, and pathwise conservation on a common
event. Existence of such a process for arbitrary singular initial states
is a separate question.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace KacLandau
open SDE

variable {n : ℕ} {Ω : Type*}

/-- The increments in the particle sums are those of the antisymmetric
Brownian array when the product construction is used. -/
theorem SDE.oriented_increment (B : ℝ≥0 → Ω → ℝ) (s t : ℝ) (ω : Samples n Ω)
    (i j : Fin n) (a : Axis) :
    oriented (upperIncrement (driver B) s t ω) i j a =
      Z B i j a t.toNNReal ω - Z B i j a s.toNNReal ω := by
  unfold Z oriented upperIncrement upper increment
  split_ifs <;> simp
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {γ T : ℝ} {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}

/-- The Itô implication in §1.2 with factorized initial law. -/
theorem Article.sde (h : ItoExpansion γ T V W P) (l : -3 ≤ γ) (u : γ ≤ 1)
    (p : 0 ≤ T) {F : ℝ → PDF (Config n)} {f₀ : PDF Velocity}
    (laws : ∀ t ∈ Icc 0 T, HasLaw (V t) (F t).prob P)
    (initial : HasLaw (V 0) (f₀.tensor n).prob P)
    (bounded : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, F t x ≤ M) :
    (∀ i a t, t ∈ Icc 0 T → TendstoInMeasure P (particleSum γ V W i a t) atTop
      (fun ω => V t ω i a - V 0 ω i a -
        ∫ s in Ioc 0 t, (2 / (n:ℝ)) * ∑ j, drift γ (V s ω i - V s ω j) a)) ∧
    IntegratedWeak (landauMaster γ n) T (f₀.tensor n) F ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      momentum (V t ω) = momentum (V 0 ω) ∧ energy (V t ω) = energy (V 0 ω)) :=
  ⟨h.particle_equation,h.master_equation l u p laws initial bounded,h.momentum_energy⟩

end KacLandau
end

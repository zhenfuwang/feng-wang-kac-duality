import KacLandau.SDEMeshPath
import KacLandau.SDEJointArray

/-!
# The weak particle SDE of Section 1.2

The scalar coordinates of the upper triangle are indexed by `Channel n`.
Each pair path takes values in the three-dimensional velocity space.
All independence statements use the same probability measure as the particles.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace KacLandau.SDE
open Driver

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Coordinate of the velocity increment after subtracting its integrated drift. -/
def netChange (γ : ℝ) (V : ℝ → Ω → Config n) (i : Fin n) (a : Axis) (t : ℝ) (q : Ω) :=
  V t q i a - V 0 q i a -
    ∫ u in Ioc 0 t, (2 / (n:ℝ)) * ∑ j, drift γ (V u q i - V u q j) a

/-- Uniform left sums written with the ordered antisymmetric drivers. -/
def orderedSums (γ : ℝ) (V : ℝ → Ω → Config n)
    (Z : Fin n → Fin n → ℝ≥0 → Ω → Velocity) (i : Fin n) (a : Axis) (t : ℝ)
    (k : ℕ) (q : Ω) :=
  ∑ l : Fin (k+1), √(2 / (n:ℝ)) * ∑ j, ∑ r,
    sigma γ (V (SDE.mesh k t l) q i - V (SDE.mesh k t l) q j) a r *
      (Z i j (SDE.mesh k t (l.val+1)).toNNReal q r - Z i j (SDE.mesh k t l).toNNReal q r)

/-- A weak realization for the prescribed initial law, one-time densities
and joint filtration. The coefficient integrability and sum limits refer
to the full singular coefficients with the diagonal convention of §1.2. -/
structure ParticleSystem (γ T M : ℝ) (f₀ : PDF Velocity) (F : ℝ → PDF (Config n))
    (V : ℝ → Ω → Config n) (Y : Channel n → ℝ≥0 → Ω → ℝ)
    (Z : Fin n → Fin n → ℝ≥0 → Ω → Velocity)
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop where
  initial : HasLaw (V 0) (f₀.tensor n).prob μ
  laws : ∀ t : ℝ≥0, HasLaw (V t) (F t).prob μ
  exchangeable : ∀ t, Exchangeable (F t).prob
  cap : ∀ t x, F t x ≤ M^n
  master : IntegratedWeak (landauMaster γ n) T (f₀.tensor n) F
  ito : ItoExpansion γ T V Y μ
  paths : ∀ q, Continuous (fun t => V t q)
  adapted : StronglyAdapted ℱ (fun t : ℝ≥0 => V t)
  conservation : ∀ q t, momentum (V t q) = momentum (V 0 q) ∧ energy (V t q) = energy (V 0 q)
  independent : IndepFun (V 0) (ArrayLaw.view Y) μ
  increments : ArrayLaw.IncrementsLaw Y ℱ μ
  future : ∀ t, Indep (ℱ t)
    (MeasurableSpace.comap (ArrayLaw.view (ArrayLaw.shifted Y t)) inferInstance) μ
  noise : AntisymmetricBrownian Z ℱ μ
  upper : ∀ i j (h : i < j) t q a, Z i j t q a = Y (channel h a) t q
  coefficients : ∀ᵐ q ∂μ, ∀ i a (t : ℝ≥0),
    IntegrableOn (fun u => (2 / (n:ℝ)) * ∑ j, drift γ (V u q i - V u q j) a) (Ioc 0 (t:ℝ)) ∧
    IntegrableOn (fun u => ‖particleRow γ (V u q) i a‖^2) (Ioc 0 (t:ℝ))
  integrals : ∀ᵐ q ∂μ, ∀ i a, Continuous (fun t : ℝ≥0 => netChange γ V i a t q)
  equation : ∀ i a (t : ℝ≥0), TendstoInMeasure μ (orderedSums γ V Z i a t) atTop
    (netChange γ V i a t)

end KacLandau.SDE
end

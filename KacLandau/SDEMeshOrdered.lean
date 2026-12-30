import KacLandau.SDEMeshLocalization
import KacLandau.SDEMeshLaw

/-! # Convergence of the antisymmetric sums in Section 1.2 -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


open MaxwellMolecules Approx
variable {C : ℝ} {Z : Fin n → Fin n → ℝ≥0 → Source n Ω → Velocity}

/-- The ordered stochastic sums are insensitive to fixed-time modifications.
This allows one to replace every coordinate by its continuous version. -/
theorem ordered_limit (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ i j t, Z i j t =ᵐ[source n μ] L.pairPath I i j t)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (i : Fin n) (a : Axis) (t : ℝ≥0) :
    TendstoInMeasure (source n μ)
      (fun k q => ∑ l : Fin (k+1), √(2 / (n:ℝ)) * ∑ j, ∑ r,
        sigma γ (X (SDE.mesh k t l).toNNReal q.1 i - X (SDE.mesh k t l).toNNReal q.1 j) a r *
          (Z i j (SDE.mesh k t (l.val+1)).toNNReal q r -
            Z i j (SDE.mesh k t l).toNNReal q r)) atTop
      (fun q => X t q.1 i a - X 0 q.1 i a -
        ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
          (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a) := by
  have h := L.particle_limit I H lo hi (W := L.channels I)
    (fun _ _ => EventuallyEq.rfl) p i a t
  refine h.congr_left fun k => ?_
  have d : ∀ᵐ q ∂source n μ, ∀ (m : ℕ) (j : Fin n),
      Z i j (SDE.mesh k t m).toNNReal q = L.pairPath I i j (SDE.mesh k t m).toNNReal q :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => e _ _ _
  filter_upwards [d] with q w
  simp_rw [w]
  exact L.ordered_particle_sum I i a t k q

end WienerIntegral
end KacLandau.SDE.Driver
end

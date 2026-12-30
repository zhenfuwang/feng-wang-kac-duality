import KacLandau.SDEMeshArray
import KacLandau.SDEJointObserved

/-! # Continuity of the limiting stochastic integrals -/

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

theorem compensated_continuous (A : MartingaleSystem γ X m μ)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (d : ContDiff ℝ 2 f) :
    ∀ᵐ q ∂source n μ, Continuous (fun t : ℝ≥0 => compensated γ (liftPath X) f t q) := by
  let a (k : ℕ) : Elementary n (Past X m) :=
    ⟨0,0,le_rfl,Set.univ,MeasurableSet.univ,shellCut k * f,(shellCut_smooth k).mul d,
      (shellCut_support k).mul_right⟩
  have y : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  filter_upwards [y.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_all_iff.mpr fun k => Terminal.observable_cont A (a k))] with q h
  obtain ⟨k,b⟩ := (shell_eventually (X 0 q.1)).exists
  refine ((h k).sub (continuous_const (y := (a k).f (X 0 q.1)))).congr ?_
  intro u
  have v (s) (_ : s ∈ Icc (0:ℝ) u) : shellCut k (liftPath X s q) = 1 := by
    rw [liftPath,shell_along p]
    exact b
  rw [← (sums_localize d ⟨u.coe_nonneg,le_rfl⟩ γ (fun _ _ _ => 0) k 0 q v).2]
  simp only [a,compensated,liftPath,observableMartingale,potential,Real.toNNReal_coe,
    Real.toNNReal_zero,Pi.sub_apply,sub_right_comm]

def particleGain (γ : ℝ) (X : ℝ≥0 → Ω → Config n) (i : Fin n) (a : Axis)
    (t : ℝ≥0) (q : Source n Ω) :=
  X t q.1 i a - X 0 q.1 i a - ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
    (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a

theorem particleGain_continuous (A : MartingaleSystem γ X m μ)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) :
    ∀ᵐ q ∂source n μ, ∀ i a, Continuous (fun t => particleGain γ X i a t q) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
  have e := compensated_continuous A p (coord (i,a)).contDiff
  unfold compensated liftPath at e
  simpa only [particleGain,coord_apply,coordinate_generator,Real.toNNReal_coe,
    Real.toNNReal_zero] using e

end WienerIntegral
end KacLandau.SDE.Driver
end

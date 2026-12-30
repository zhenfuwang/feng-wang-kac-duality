import KacLandau.HierarchyChargeSource

/-!
# The exchange adjoint on a compact section

Test the interaction of the first particle with a second particle
weighted by ψ. The two mixed first derivatives disappear on integrating
out that second particle. The remaining term is div b * (P ψ).
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}

open Finset

theorem pair_average {ψ : Velocity → ℝ} (v : Velocity)
    (p : Spatial γ (fun y => P y * ψ y)) :
    (∫ w, directedRatio γ P (v,w) * ψ w ∂P.prob) =
      contract (aBar γ (fun y => P y * ψ y) v) (hess P.val v) / P v := by
  let g (y : Velocity) := P y * ψ y
  let K (i j : Axis) (w : Velocity) := diffusion γ (v-w) i j * g w * hess P.val v i j
  have a (i j) : Integrable (K i j) := ((p.ma i j).int' p.rap v).mul_const _
  have b : (∫ w, ∑ i, ∑ j, K i j w) = contract (aBar γ g v) (hess P.val v) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ (fun j _ => a i j))]
    simp only [integral_finsetSum _ (fun j _ => a _ j),K,integral_mul_const,
      contract,aBar,convolve_eq]
  rw [PDF.expect,← b,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [directedRatio,directedHessian,contract,sum_div,mul_sum,sum_mul,K,g]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem adjoint {ψ : Velocity → ℝ} {v : Velocity} (h : 0 < P v)
    (p : Spatial γ (fun y => P y * ψ y)) :
    -(∫ w, mixedRaw γ P.val (fun y => P y * ψ y) v w) / P v =
      cBar γ (fun y => P y * ψ y) v - ∫ w, directedRatio γ P (v,w) * ψ w ∂P.prob := by
  rw [p.mixed_raw_marginal,pair_average _ p]
  field_simp
  ring

end KacLandau.Hierarchy.Exchange
end

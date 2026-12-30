import KacLandau.AppendixNextUnique

/-! # Variational Euclidean Fisher information of the full particle law -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher

/-- Compactly supported fields on the entire configuration space.
The norm used in the quadratic penalty is the Euclidean norm in all
coordinates, even though `Config n` carries the product topology. -/
structure Field (n : ℕ) where
  val : Config n → Config n
  smooth : ContDiff ℝ 1 val
  support : HasCompactSupport val

def div (v : Field n) (x : Config n) :=
  LinearMap.trace ℝ (Config n) (fderiv ℝ v.val x).toLinearMap

def integrand (v : Field n) (x : Config n) :=
  2 * div v x - energy (v.val x)

theorem integrand_cont (v : Field n) : Continuous (integrand v) := by
  let L : (Config n →L[ℝ] Config n) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (Config n)).comp (ContinuousLinearMap.coeLM ℝ)
  have d : Continuous (div v) :=
    L.continuous_of_finiteDimensional.comp (v.smooth.continuous_fderiv (by decide))
  exact (continuous_const.mul d).sub (energy_cont.comp v.smooth.continuous)

theorem integrand_support (v : Field n) : HasCompactSupport (integrand v) := by
  have d : HasCompactSupport (div v) :=
    (v.support.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] Config n =>
      LinearMap.trace ℝ (Config n) A.toLinearMap) (by simp)
  have e : HasCompactSupport (energy ∘ v.val) := v.support.comp_left (by simp [energy,total,kinetic])
  exact (d.comp_left (g := fun z => (2:ℝ) * z) (by simp)).sub e

theorem integrand_int (v : Field n) : Integrable (integrand v) :=
  (integrand_cont v).integrable_of_hasCompactSupport (integrand_support v)

end JointFisher

/-- Total Fisher information on the joint law, in its distributional
variational formulation. Infinite information is allowed. -/
def PDF.jointFisher (P : PDF (Config n)) : ENNReal :=
  ⨆ v : JointFisher.Field n, ENNReal.ofReal (∫ x, JointFisher.integrand v x ∂P.prob)

theorem PDF.same_jointFisher (h : P.prob = Q.prob) : P.jointFisher = Q.jointFisher := by
  rw [PDF.jointFisher,PDF.jointFisher,h]

namespace JointFisher
variable {C : ℝ}

theorem le_iff (z : 0 ≤ C) :
    P.jointFisher ≤ ENNReal.ofReal C ↔
      ∀ v : Field n, (∫ x, integrand v x ∂P.prob) ≤ C := by
  simp only [PDF.jointFisher,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff z]

theorem le (v : Field n) (h : P.jointFisher ≠ ⊤) :
    (∫ x, integrand v x ∂P.prob) ≤ P.jointFisher.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).mp (le_iSup (fun w : Field n =>
    ENNReal.ofReal (∫ x, integrand w x ∂P.prob)) v)

end JointFisher

end KacLandau
end

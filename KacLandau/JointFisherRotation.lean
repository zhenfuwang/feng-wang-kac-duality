import KacLandau.JointFisherBasic

/-! # The Euclidean Fisher test under one binary rotation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher

variable (v : Field n) (A : Config n ≃L[ℝ] Config n)

/-- Conjugation of vector fields by an invertible linear map. -/
def pull : Field n where
  val := A.symm ∘ v.val ∘ A
  smooth := A.symm.contDiff.comp (v.smooth.comp A.contDiff)
  support := (v.support.comp_homeomorph A.toHomeomorph).comp_left (map_zero A.symm)

theorem div_pull (x : Config n) : div (pull v A) x = div v (A x) := by
  have b := ((v.smooth.differentiable (by decide) (A x)).hasFDerivAt.comp x A.hasFDerivAt)
  have j := (A.symm.hasFDerivAt.comp x b).fderiv
  change LinearMap.trace ℝ (Config n) (fderiv ℝ (A.symm ∘ v.val ∘ A) x).toLinearMap = _
  rw [j]
  exact LinearMap.trace_conj' (fderiv ℝ v.val (A x)).toLinearMap A.symm.toLinearEquiv

def rotate (l : Label n) (t : ℝ) :=
  pull v (collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 t).toContinuousLinearEquiv

theorem integrand_rotate (l : Label n) (t : ℝ) (x : Config n) :
    integrand (rotate v l t) x = integrand v (hit l t x) := by
  unfold integrand rotate
  rw [div_pull]
  change 2 * div v (hit l t x) - energy (hit l (-t) (v.val (hit l t x))) = _
  simp only [hit,collide_energy]

theorem weight_zero (m : ℕ) (l : Label n) (x : Config n) :
    weight 0 m l x = reserve n * radius m := by
  simp [weight,freq]

theorem batch_bound (m n : ℕ) :
    2 * (∑ _ : Label n, reserve n * radius m) ≤ 1 := by
  have h := (batch 0 m n).bound 0
  simpa only [batch,edge,weight_zero] using h

end JointFisher

end KacLandau
end

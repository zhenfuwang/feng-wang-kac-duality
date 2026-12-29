import KacLandau.Master

/-!
# Appendix A. The truncated master operator with artificial diffusion

In Cartesian coordinates the radial cutoff multiplies the entire pair
operator. There is no derivative of the cutoff in this formula, since the
Landau matrix kills the radial direction. The angular formula makes the
sign at a spatial extremum transparent.
-/

noncomputable section
open Finset
namespace KacLandau.Barrier

variable {n : ℕ}

/-- Each of the three axes of each particle contributes one second derivative. -/
def laplacian (φ : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ i, ∑ a, fderiv ℝ (fderiv ℝ φ) x (Pi.single i (basis a)) (Pi.single i (basis a))

/-- Cartesian form of the regularization in Appendix A. -/
def regularized (γ ε : ℝ) (χ : ℝ → ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => (∑ i, ∑ j, χ (‖x i - x j‖ / ε) *
      pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x)) /
      (2 * (n:ℝ)) + ε * laplacian φ x

theorem regularized_angular (γ ε : ℝ) (χ : ℝ → ℝ) {φ : Config n → ℝ}
    (d : ContDiff ℝ 2 φ) (x : Config n) :
    regularized γ ε χ n φ x =
      (∑ l : Label n, χ (‖rel l x‖ / ε) * (‖rel l x‖ ^ γ * angular l φ x) / n) +
      ε * laplacian φ x := by
  have eq (i j : Fin n) (a b : Axis) :
      angular (i,j,a,b) φ x = jet (x i - x j) a b (relGrad i j φ x) (relHess i j φ x) := by
    rw [angular_eq _ _ _ d]
    exact jet_eval (kick i j) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) _ _ _
  simp only [regularized,Fintype.sum_prod_type,eq,rel,← sum_div,← mul_sum]
  have e (z : Velocity) (p : Vec) (H : Mat) :
      ‖z‖ ^ γ * ∑ a, ∑ b, jet z a b p H = pairOp γ z p H / 2 := by
    simpa only [← mul_sum] using jet_sum γ z p H
  simp only [e,← mul_div_assoc,← sum_div]
  ring

end KacLandau.Barrier
end

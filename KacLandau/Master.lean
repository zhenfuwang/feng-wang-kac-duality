import KacLandau.AngularFormula
import KacLandau.Coordinates

/-! # The weak Landau master equation in Cartesian form -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

variable {n : ℕ}

/-- D_i - D_j in a Cartesian direction. -/
def relGrad (i j : Fin n) (φ : Config n → ℝ) (x : Config n) : Vec :=
  fun a => fderiv ℝ φ x (kick i j (basis a))

def relHess (i j : Fin n) (φ : Config n → ℝ) (x : Config n) : Mat :=
  fun a b => fderiv ℝ (fderiv ℝ φ) x (kick i j (basis a)) (kick i j (basis b))

/-- The generator in the weak formulation just before (1.4) of the paper.
Here `pairOp` contracts a with the second derivatives and adds 2 b · D. -/
def landauMaster (γ : ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => (∑ i, ∑ j, pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x)) /
    (2 * (n:ℝ))

theorem master_eq (γ : ℝ) {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ) :
    master γ n φ = landauMaster γ n φ := by
  funext x
  have eq (i j : Fin n) (a b : Axis) :
      angular (i,j,a,b) φ x = jet (x i - x j) a b (relGrad i j φ x) (relHess i j φ x) := by
    rw [angular_eq _ _ _ d]
    exact jet_eval (kick i j) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) _ _ _
  simp only [master,Fintype.sum_prod_type,eq,rel,← sum_div,jet_sum,landauMaster]
  ring

theorem master_consistent {γ : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) (n : ℕ) :
    (collisions γ n).Consistent (landauMaster γ n) := by
  intro φ d k
  rw [← master_eq γ d]
  exact collision_consistent a b n φ d k

theorem master_limit {γ T M t : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1)
    {f : PDF Velocity} {F : ℝ → PDF (Config n)}
    (q : UniqueWeak (landauMaster γ n) T (f.tensor n) F)
    (e : NormalEnergy f) (hm : 1 ≤ M) (c : ∀ᵐ x, f x ≤ M)
    (ht : t ∈ Set.Icc 0 T) :
    Scheme.ParticleLimit (collisions γ n) (f.tensor n) (F t) (M^n) t :=
  Scheme.particle_limit (master_consistent a b n) (collision_reversible _ _)
    (collision_conservative _ _) (collision_equivariant _ _) q e hm c ht

end KacLandau
end

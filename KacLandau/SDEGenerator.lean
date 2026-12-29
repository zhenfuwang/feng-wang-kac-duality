import KacLandau.SDEEdges

/-!
# Itô generator of the Kac system

Each independent direction is indexed by one edge and one spatial axis.
The relative Hessian contains both mixed derivatives with negative signs.
-/

noncomputable section
open Finset
namespace KacLandau.SDE

variable {n : ℕ} (γ : ℝ) (φ : Config n → ℝ) (x : Config n)

def generator (γ : ℝ) (n : ℕ) : Generator (Config n) := fun φ x =>
  fderiv ℝ φ x (field γ x) + (1 / 2 : ℝ) *
    ∑ e ∈ edges n, ∑ a, fderiv ℝ (fderiv ℝ φ) x (noise γ x e a) (noise γ x e a)

theorem noise_contraction (e : Fin n × Fin n) :
    ∑ a, fderiv ℝ (fderiv ℝ φ) x (noise γ x e a) (noise γ x e a) =
      (2 / (n:ℝ)) * contract (diffusion γ (x e.1 - x e.2)) (relHess e.1 e.2 φ x) := by
  rw [← sigma_contraction,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [noise,map_smul,_root_.smul_apply,smul_eq_mul,← mul_assoc,← sq,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 / (n:ℝ))]
  rw [expand_bilinear (kick e.1 e.2)]
  rfl

private theorem pair_swap (i j : Fin n) :
    pairOp γ (x j - x i) (relGrad j i φ x) (relHess j i φ x) =
    pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x) := by
  have k (v : Velocity) : kick j i v = -kick i j v := by
    funext r
    rw [kick_apply,Pi.neg_apply,kick_apply,neg_sub]
  rw [← neg_sub (x i)]
  simp only [pairOp,contract,dot,diffusion_neg,drift_neg,relGrad,relHess,k,
    map_neg,_root_.neg_apply,neg_neg,neg_mul_neg]

theorem generator_eq_master : generator γ n φ x = landauMaster γ n φ x := by
  let p (i j : Fin n) := pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x)
  have d (i) : p i i = 0 := by simp [p,pairOp,contract,dot]
  change _ = (∑ i, ∑ j, p i j) / (2 * (n:ℝ))
  rw [generator,field,map_smul,map_sum,smul_eq_mul,sum_edges p d,sum_div,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [noise_contraction,expand_linear (kick e.1 e.2)]
  unfold p
  rw [pair_swap γ φ x e.1 e.2]
  change (2 / (n:ℝ)) * dot (drift γ (x e.1 - x e.2)) (relGrad e.1 e.2 φ x) + _ = _
  unfold pairOp
  ring

end KacLandau.SDE
end

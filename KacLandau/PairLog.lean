import KacLandau.PairPower

/-! # A regular approximation to the two-particle logarithmic generator -/

noncomputable section
open Finset
namespace KacLandau.Offset

variable (b : Offset) (γ : ℝ) (P : PDF Velocity) (v w : Velocity)

def rate (v : Velocity) := matSq (b.H P v) + b.S P v ^ 2 + b.S P v

def relativeH (v w : Velocity) : Mat := fun i j =>
  (b.H P v i j + b.H P w i j) + b.gap P v w i * b.gap P v w j

def quotient (v w : Velocity) := pairOp γ (v-w) (b.gap P v w) (b.relativeH P v w)

def approxCost (z : Velocity × Velocity) := P z.1 * P z.2 * b.quotient γ P z.1 z.2 ^ 2

theorem approxCost_nn (z) : 0 ≤ b.approxCost γ P z :=
  mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (sq_nonneg _)

theorem rate_nn : 0 ≤ b.rate P v :=
  add_nonneg (add_nonneg (matSq_nn _) (sq_nonneg _)) (b.S_nn _ _)

theorem rate_diss : P v * b.rate P v ≤ b.diss P v :=
  mul_le_mul_of_nonneg_right (b.le_g _ _) (b.rate_nn _ _)

theorem gap_S : vecSq (b.gap P v w) ≤ 2 * (b.S P v + b.S P w) := by
  rw [vecSq,S,S,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => sq_diff _ _

theorem gap_rate : vecSq (b.gap P v w) ≤ 2 * (b.rate P v + b.rate P w) :=
  (b.gap_S P v w).trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_left (add_nonneg (matSq_nn _) (sq_nonneg _)))
      (le_add_of_nonneg_left (add_nonneg (matSq_nn _) (sq_nonneg _)))) (by norm_num))

theorem outer_sq (i j : Axis) :
    (b.gap P v w i * b.gap P v w j)^2 ≤ 8 * (b.S P v ^ 2 + b.S P w ^ 2) := by
  rw [mul_pow]
  have g := b.gap_S P v w
  have h := mul_le_mul ((vecSq_le _ i).trans g) ((vecSq_le _ j).trans g)
    (sq_nonneg _) ((vecSq_nn _).trans g)
  linarith only [h,sq_pair (b.S P v) (b.S P w)]

theorem relativeH_sq (i j : Axis) :
    b.relativeH P v w i j ^ 2 ≤ 16 * (b.rate P v + b.rate P w) := by
  unfold relativeH rate
  refine (sq_pair _ _).trans ?_
  linarith only [sq_pair (b.H P v i j) (b.H P w i j),b.outer_sq P v w i j,
    matSq_le (b.H P v) i j,matSq_le (b.H P w) i j,matSq_nn (b.H P v),matSq_nn (b.H P w),
    b.S_nn P v,b.S_nn P w]

theorem diffusion_part :
    (contract (diffusion γ (v-w)) (b.relativeH P v w))^2 ≤
      5184 * pairPower γ (v-w) * (b.rate P v + b.rate P w) := by
  have h (i j) : (diffusion γ (v-w) i j * b.relativeH P v w i j)^2 ≤
      64 * pairPower γ (v-w) * (b.rate P v + b.rate P w) := by
    rw [mul_pow]
    exact (mul_le_mul (diffusion_sq _ _ _ _) (b.relativeH_sq P v w i j)
      (sq_nonneg _) (mul_nonneg (by norm_num) (pairPower_nn _ _))).trans_eq (by ring)
  unfold contract
  exact (sq_sum3_le (u := fun i => ∑ j, diffusion γ (v-w) i j * b.relativeH P v w i j)
    (fun i => sq_sum3_le (u := fun j => diffusion γ (v-w) i j * b.relativeH P v w i j)
      (h i))).trans_eq (by ring)

variable {γ}

theorem drift_part (l : -3 ≤ γ) :
    (dot (drift γ (v-w)) (b.gap P v w))^2 ≤
      72 * pairPower γ (v-w) * (b.rate P v + b.rate P w) +
      36 * localPow (-4) (v-w) * vecSq (b.gap P v w) := by
  have n := pairPower_nn γ (v-w)
  have h (i) : (drift γ (v-w) i * b.gap P v w i)^2 ≤
      4 * (pairPower γ (v-w) + localPow (-4) (v-w)) * vecSq (b.gap P v w) := by
    rw [mul_pow]
    exact mul_le_mul (drift_sq l _ _) (vecSq_le _ _) (sq_nonneg _)
      (mul_nonneg (by norm_num) (add_nonneg n (localPow_nn _ _)))
  unfold dot
  linarith only [sq_sum3_le (u := fun i => drift γ (v-w) i * b.gap P v w i) h,
    mul_le_mul_of_nonneg_left (b.gap_rate P v w) n]

theorem quotient_sq (l : -3 ≤ γ) :
    b.quotient γ P v w ^ 2 ≤
      10944 * pairPower γ (v-w) * (b.rate P v + b.rate P w) +
      288 * localPow (-4) (v-w) * vecSq (b.gap P v w) := by
  unfold quotient pairOp
  refine (sq_pair _ _).trans ?_
  linarith only [b.diffusion_part γ P v w,b.drift_part P v w l]

end KacLandau.Offset
end

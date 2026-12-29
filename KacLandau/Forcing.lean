import KacLandau.Tangent

/-! # Control of the flux relative to a rough initial density -/

noncomputable section
open Finset
namespace KacLandau

def residual (P Q : PDF Velocity) (p : Velocity → Vec) (v : Velocity) : Vec :=
  fun i => dx i P.val v - Q v * p v i

def forcing (γ : ℝ) (P Q : PDF Velocity) (p : Velocity → Vec) (v : Velocity) : Vec :=
  fun i => (∑ j, aBar γ P.val v i j * (Q v * p v j)) - bBar γ P.val v i * P v

theorem flux_decomp (γ : ℝ) (P Q : PDF Velocity) (p : Velocity → Vec) (v : Velocity) :
    dot (residual P Q p v) (flux γ P.val v) =
      form (aBar γ P.val v) (residual P Q p v) (residual P Q p v) +
      dot (residual P Q p v) (forcing γ P Q p v) := by
  rw [dot,form,contract,dot,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [flux,forcing,mul_sub,mul_sub,← add_sub_assoc]
  congr 1
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold outer residual
  ring

namespace Slice

variable {γ M N : ℝ} {P Q : PDF Velocity} (s : Slice γ M N P) (d : Profile P.val)
    (p : Velocity → Vec) (v : Velocity) (i j : Axis)
include s d

theorem force_A (q : Q v ≤ M) :
    (aBar γ P.val v i j * (Q v * p v j)) ^ 2 ≤
      budget M N ^ 2 * M * br γ v * infoDensity γ Q p v := by
  have a := sq_of_abs (s.A_le d v i j)
  rw [mul_pow,br_sq] at a
  have e : br (2*(γ+2)) v ≤ br γ v * br (fisherOrder γ) v := by
    rw [br_mul]
    exact br_mono (by linarith [fisher_lower γ]) v
  have h := mul_le_mul (show Q v ^ 2 ≤ M * Q v from
    (sq _).le.trans (mul_le_mul_of_nonneg_right q (Q.nonneg _)))
    (vecSq_le (p v) j) (sq_nonneg _) (mul_nonneg (zero_le_one.trans s.one) (Q.nonneg _))
  have k := a.trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [mul_pow,mul_pow,infoDensity]
  exact (mul_le_mul k h (by positivity) ((sq_nonneg _).trans k)).trans_eq (by ring)

theorem force_B (q : P v ≤ M) :
    (bBar γ P.val v i * P v)^2 ≤ budget M N ^ 2 * M * br γ v * momentDensity γ P v := by
  have a := sq_of_abs (s.B_le d v i)
  rw [mul_pow,br_sq] at a
  have e : br (2*(γ+1)) v ≤ br γ v * br (momentOrder γ) v := by
    rw [br_mul]
    exact br_mono (by linarith [s.hi,momentOrder_ge γ]) v
  have h : P v ^ 2 ≤ M * P v := (sq _).le.trans (mul_le_mul_of_nonneg_right q (P.nonneg _))
  have k := a.trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [mul_pow,momentDensity]
  exact (mul_le_mul k h (sq_nonneg _) ((sq_nonneg _).trans k)).trans_eq (by ring)

theorem force_le (u : P v ≤ M) (q : Q v ≤ M) :
    (forcing γ P Q p v i)^2 ≤
      18 * budget M N ^ 2 * M * br γ v * (infoDensity γ Q p v + momentDensity γ P v) := by
  unfold forcing
  refine (sq_diff _ _).trans ?_
  have h := sq_sum3_le (u := fun j => aBar γ P.val v i j * (Q v * p v j))
    (fun j => s.force_A d p v i j q)
  have k := s.force_B d v i u
  linarith only [h,k,sq_nonneg (bBar γ P.val v i * P v)]

theorem force_dot (u : P v ≤ M) (q : Q v ≤ M) (z : Vec) :
    (dot z (forcing γ P Q p v))^2 ≤
      (54 * budget M N ^ 2 * M) * (br γ v * vecSq z) *
        (infoDensity γ Q p v + momentDensity γ P v) := by
  unfold dot
  refine (sq_sum3 _).trans ?_
  let C := 18 * budget M N ^ 2 * M * br γ v * (infoDensity γ Q p v + momentDensity γ P v)
  have h : (∑ i, (z i * forcing γ P Q p v i)^2) ≤ vecSq z * C := by
    rw [vecSq,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (s.force_le d p v i u q) (sq_nonneg _)
  unfold C at h
  linarith only [h]

theorem flux_le (e : NormalEnergy P) (u : P v ≤ M) (q : Q v ≤ M) :
    -dot (residual P Q p v) (flux γ P.val v) ≤
      (54 * budget M N ^ 2 * M) / coercivity γ M *
        (infoDensity γ Q p v + momentDensity γ P v) := by
  have k := elliptic v (show Spatial γ P.val from ⟨d,s.lo,s.hi⟩) e s.one s.cap (residual P Q p v)
  have h := sq_young' (coercivity_pos γ s.one)
    (mul_nonneg (br_pos γ v).le (vecSq_nn (residual P Q p v)))
    (add_nonneg (infoDensity_nn γ Q p v) (momentDensity_nn γ P v))
    (mul_nonneg (by positivity) (zero_le_one.trans s.one)) (s.force_dot d p v u q _)
  rw [flux_decomp]
  linarith only [k,h]

end Slice
end KacLandau
end

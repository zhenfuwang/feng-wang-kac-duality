import KacLandau.Weights

/-! # Regularized logarithmic derivatives -/

noncomputable section
open Finset MeasureTheory
open scoped ContDiff
namespace KacLandau

structure Offset where
  ε : ℝ
  pos : 0 < ε

namespace Offset
variable (b : Offset) (P : PDF Velocity) (v : Velocity) (i j : Axis)

def g (v : Velocity) := P v + b.ε
def p (i : Axis) (v : Velocity) := dx i P.val v / b.g P v
def H (v : Velocity) : Mat := fun i j => dx i (b.p P j) v
def S (v : Velocity) := ∑ i, b.p P i v ^ 2
def e (v : Velocity) := b.g P v * b.S P v

theorem g_ge : b.ε ≤ b.g P v := le_add_of_nonneg_left (P.nonneg _)
theorem le_g : P v ≤ b.g P v := le_add_of_nonneg_right b.pos.le
theorem g_pos : 0 < b.g P v := b.pos.trans_le (b.g_ge _ _)
theorem S_nn : 0 ≤ b.S P v := sum_nonneg fun _ _ => sq_nonneg _
theorem e_nn : 0 ≤ b.e P v := mul_nonneg (b.g_pos _ _).le (b.S_nn _ _)

theorem p_mul : b.p P i v * b.g P v = dx i P.val v :=
  div_mul_cancel₀ _ (b.g_pos P v).ne'

theorem g_mul : b.g P v * b.p P i v = dx i P.val v := by rw [mul_comm,b.p_mul]
theorem sum_p : (∑ i, b.p P i v * dx i P.val v) = b.e P v := by
  simp only [e,S,mul_sum,sq,← mul_assoc,b.g_mul,mul_comm (dx _ P.val v)]

theorem p_le : b.p P i v ^ 2 ≤ b.S P v :=
  single_le_sum (f := fun j => b.p P j v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

variable {P} (a : Profile P.val)

theorem g_diff (a : Profile P.val) : Differentiable ℝ (b.g P) :=
  a.diff.add (differentiable_const _)

theorem dx_g (a : Profile P.val) : dx i (b.g P) v = dx i P.val v := by
  unfold g
  rw [dx_add _ _ a.diff (differentiable_const _),dx_const,add_zero]

theorem p_diff (a : Profile P.val) : Differentiable ℝ (b.p P i) :=
  diff_quot (a.dx_diff i) (b.g_diff a) fun x => (b.g_pos _ x).ne'

theorem S_diff (a : Profile P.val) : Differentiable ℝ (b.S P) :=
  Differentiable.fun_sum (u := univ) (A := fun i v => b.p P i v ^ 2)
    fun i _ => (b.p_diff i a).fun_pow 2

theorem e_diff (a : Profile P.val) : Differentiable ℝ (b.e P) :=
  (b.g_diff a).mul (b.S_diff a)

theorem H_eq (a : Profile P.val) :
    b.H P v i j = hess P.val v i j / b.g P v - b.p P i v * b.p P j v := by
  unfold H p
  rw [dx_div _ _ (a.dx_diff _) (b.g_diff a) (fun x => (b.g_pos _ _).ne'),
    b.dx_g _ _ a,dx_dx _ _ _ a.smooth]
  ring

theorem hess_eq (a : Profile P.val) :
    hess P.val v i j = b.g P v * (b.H P v i j + b.p P i v * b.p P j v) := by
  rw [b.H_eq v i j a,sub_add_cancel,mul_div_cancel₀ _ (b.g_pos _ _).ne']

theorem H_symm (a : Profile P.val) : b.H P v i j = b.H P v j i := by
  rw [b.H_eq v i j a,b.H_eq v j i a,hess_symm a.smooth,mul_comm (b.p P i v)]

theorem dx_S (a : Profile P.val) :
    dx i (b.S P) v = ∑ k, 2 * b.p P k v * b.H P v i k := by
  unfold S
  rw [dx_sum _ _ univ (h := fun k x => b.p P k x ^ 2) (fun _ _ => (b.p_diff _ a).pow _)]
  exact sum_congr rfl fun k _ => dx_sq _ _ (b.p_diff k a)

theorem g_growth (a : Profile P.val) : Growth (b.g P) := a.rap.growth.add (growth_const _)

theorem inv_growth (a : Profile P.val) : Growth (fun v => (b.g P v)⁻¹) :=
  (b.g_growth a).inv b.pos (b.g_ge P)

theorem p_rap (a : Profile P.val) : Rapid (b.p P i) := by
  unfold p
  simp only [div_eq_mul_inv]
  exact (a.rap_dx _).mul_growth (b.inv_growth a)

theorem H_rap (a : Profile P.val) : Rapid (fun v => b.H P v i j) := by
  simp only [b.H_eq _ _ _ a,div_eq_mul_inv]
  exact ((a.hess _ _).mul_growth (b.inv_growth a)).sub ((b.p_rap _ a).mul (b.p_rap _ a))

theorem S_rap (a : Profile P.val) : Rapid (b.S P) :=
  rapid_sum univ (h := fun i v => b.p P i v ^ 2) fun _ _ => (b.p_rap _ a).sq

theorem dx_S_rap (a : Profile P.val) : Rapid (dx i (b.S P)) := by
  rw [show dx i (b.S P) = _ from funext fun v => b.dx_S v i a]
  exact rapid_sum univ (h := fun k v => 2 * b.p P k v * b.H P v i k)
    fun _ _ => ((growth_const _).mul_rapid (b.p_rap _ a)).mul (b.H_rap _ _ a)

theorem e_rap (a : Profile P.val) : Rapid (b.e P) := (b.g_growth a).mul_rapid (b.S_rap a)

theorem H_sq_rap (a : Profile P.val) : Rapid (fun v => matSq (b.H P v)) :=
  rapid_sum univ (h := fun i v => vecSq (b.H P v i)) fun i _ =>
    rapid_sum univ (h := fun j v => b.H P v i j ^ 2) fun _ _ => (b.H_rap _ _ a).sq

theorem p_short (a : Profile P.val) : ShortTest (b.p P i) :=
  ⟨b.p_diff i a,b.p_rap i a,fun j => b.H_rap j i a⟩

end Offset
end KacLandau
end

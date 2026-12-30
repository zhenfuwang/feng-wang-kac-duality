import KacLandau.ParabolicSmoothing
import KacLandau.Scheme

/-!
# Iterated two-step differences and uniform smoothing

Only even mesh points are needed. With step h the r-th time difference
at mesh index k is bounded by (r/t)^r times the initial norm whenever
t ≤ (k+1)h and r ≥ 1.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Parabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x : ℕ → H} {B : ℝ}

def difference (h : ℝ) (x : ℕ → H) (k : ℕ) := (2*h)⁻¹ • jump x k

def iter (x : ℕ → H) (h : ℝ) (r : ℕ) : ℕ → H := (difference h)^[r] x

theorem iter_zero (x : ℕ → H) (h : ℝ) : iter x h 0 = x := rfl

theorem iter_succ (x : ℕ → H) (h : ℝ) (r k : ℕ) :
    iter x h (r+1) k = (2*h)⁻¹ • (iter x h r (k+2) - iter x h r k) := by
  rw [iter,Function.iterate_succ_apply']
  rfl

theorem Symmetric.iter_symmetric (a : Symmetric x) (h : ℝ) (r : ℕ) : Symmetric (iter x h r) := by
  induction r with
  | zero => exact a
  | succ r ih =>
    obtain ⟨A,b⟩ := ih.difference.bounded
    refine ⟨⟨‖(2*h)⁻¹‖ * A, fun k => ?_⟩, fun i j => ?_⟩
    · rw [iter_succ,norm_smul]
      exact mul_le_mul_of_nonneg_left (b k) (norm_nonneg _)
    simp only [iter_succ,real_inner_smul_left,real_inner_smul_right]
    exact congrArg ((2*h)⁻¹ * ·) (congrArg ((2*h)⁻¹ * ·) (ih.difference.shift i j))

theorem Symmetric.iter_bound (a : Symmetric x) {h : ℝ} (p : 0 < h)
    (j r k : ℕ) (b : r*j ≤ k) :
    ‖iter x h r k‖ ≤ (1 / ((j+1:ℝ)*h))^r * ‖x 0‖ := by
  induction r generalizing k with
  | zero =>
    rw [iter_zero,pow_zero,one_mul]
    exact le_of_sq_le_sq (a.norm_anti (Nat.zero_le k)) (norm_nonneg _)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    have e := ((a.iter_symmetric h r).tail (k-j)).smoothing j
    have t : j + (k-j) = k := by omega
    have z : j + 2 + (k-j) = k + 2 := by omega
    simp only [jump,t,z,zero_add] at e
    rw [iter_succ,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (k-j) (by omega)) (by positivity))
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (show 0 < (j+1:ℝ) by positivity)).mp
    refine e.trans_eq ?_
    field_simp

def cost (B t : ℝ) (r : ℕ) := ((2*r:ℝ)/t)^r * B

theorem Symmetric.even_bound (a : Symmetric x) {h t : ℝ} (p : 0 < h) (q : 0 < t)
    (r k : ℕ) (b : t ≤ (k+1:ℝ)*(2*h)) (v : ‖x 0‖ ≤ B) :
    ‖iter x h r (2*k)‖ ≤ Parabolic.cost B t r := by
  by_cases hr : r = 0
  · subst r
    simp only [Parabolic.cost,pow_zero,one_mul,iter_zero]
    exact (le_of_sq_le_sq (a.norm_anti (Nat.zero_le _)) (norm_nonneg _)).trans v
  let j := k / r
  have m : r*j ≤ 2*k := (Nat.mul_div_le k r).trans (by omega)
  have w : k+1 ≤ (j+1)*r := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr)).mp (Nat.lt_succ_self j)
  have l : (k+1:ℝ) ≤ (j+1:ℝ)*r := by exact_mod_cast w
  have d : 1 / ((j+1:ℝ)*h) ≤ (2*r:ℝ)/t := by
    rw [div_le_div_iff₀ (by positivity) q,one_mul]
    exact b.trans ((mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 2*h)).trans_eq (by ring))
  exact (a.iter_bound p j r _ m).trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) d _) v (norm_nonneg _) (by positivity))

def double (g : Grid) : Grid where
  step m := 2 * g.step m
  pos m := mul_pos two_pos (g.pos m)
  small := by simpa using g.small.const_mul 2

def sample (x : ℕ → H) (h : ℝ) (r : ℕ) (w : H) (k : ℕ) := ⟪iter x h r (2*k),w⟫

theorem step_eq (x : ℕ → H) {h : ℝ} (p : 0 < h) (r : ℕ) (w : H) (k : ℕ) :
    sample x h r w (k+1) - sample x h r w k = (2*h) * sample x h (r+1) w k := by
  simp only [sample,iter_succ,real_inner_smul_left,inner_sub_left,Nat.mul_add,mul_one,
    ← mul_assoc,mul_inv_cancel₀ (by positivity : 2*h ≠ 0),one_mul]

end KacLandau.Parabolic
end

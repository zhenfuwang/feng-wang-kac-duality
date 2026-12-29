import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moment bounds on the discrete cube

Summation by parts on a single coordinate twice gives a linear-in-p bound
for the homogeneous chaos of degree two. Constants here need not be sharp.
The proof is deterministic, including for matrices with zero rows.
-/

noncomputable section
open Finset

namespace KacLandau.Cube

variable {ι : Type*} [DecidableEq ι]

abbrev Sign (ι : Type*) := ι → Bool

def bit (x : Sign ι) (i : ι) : ℝ := if x i then 1 else -1

def turn (i : ι) (x : Sign ι) : Sign ι := fun j => if j = i then !x j else x j

@[simp] theorem turn_turn (i : ι) (x : Sign ι) : turn i (turn i x) = x := by
  funext j
  by_cases h : j = i <;> simp [turn, h]

omit [DecidableEq ι] in
@[simp] theorem bit_sq (x : Sign ι) (i : ι) : bit x i ^ 2 = 1 := by
  unfold bit
  split <;> norm_num

@[simp] theorem bit_turn (x : Sign ι) (i : ι) : bit (turn i x) i = -bit x i := by
  cases e : x i <;> simp [bit, turn, e]

theorem bit_turn_ne (x : Sign ι) {i j : ι} (h : j ≠ i) :
    bit (turn i x) j = bit x j := by simp [bit, turn, h]

private theorem odd_diff (a b : ℝ) (p : ℕ) :
    (a-b) * (a^(2*p+1) - b^(2*p+1)) ≤
    (2*(p:ℝ)+1) * (a-b)^2 * (a^(2*p) + b^(2*p)) := by
  have h : max |a| |b| ^ (2*p) ≤ a^(2*p) + b^(2*p) := by
    rw [← (even_two_mul p).pow_abs a, ← (even_two_mul p).pow_abs b]
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hab]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ |(a-b) * (a^(2*p+1) - b^(2*p+1))| := le_abs_self _
    _ ≤ |a-b| * (|a-b| * ↑(2*p+1 : ℕ) * max |a| |b| ^ (2*p)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le a b (2*p+1)) (abs_nonneg _)
    _ = (2*(p:ℝ)+1) * (a-b)^2 * max |a| |b| ^ (2*p) := by
      push_cast
      rw [← sq_abs (a-b)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

variable [Fintype ι]

private theorem step_coord (S : Sign ι → ℝ) (i : ι) (p : ℕ) :
    ∑ x, (S x - S (turn i x)) * (S x)^(2*p+1) ≤
      (2*(p:ℝ)+1) * ∑ x, (S x - S (turn i x))^2 * (S x)^(2*p) := by
  let τ := Function.Involutive.toPerm (turn i) (turn_turn i)
  let A := fun x => (S x - S (turn i x)) * S x^(2*p+1)
  let B := fun x => (S x - S (turn i x))^2 * S x^(2*p)
  have h : ∑ x, (A x + A (τ x)) ≤
      (2*(p:ℝ)+1) * ∑ x, (B x + B (τ x)) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    change A x + A (turn i x) ≤ _ * (B x + B (turn i x))
    simp only [A, B, turn_turn]
    linear_combination odd_diff (S x) (S (turn i x)) p
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ A, Equiv.sum_comp τ B] at h
  change ∑ x, A x ≤ _ * ∑ x, B x
  linarith

private theorem step (S : Sign ι → ℝ) (d : ℝ)
    (hd : ∀ x, ∑ i, (S x - S (turn i x)) = d * S x) (p : ℕ) :
    d * ∑ x, S x ^ (2*(p+1)) ≤ (2*(p:ℝ)+1) *
      ∑ x, (∑ i, (S x - S (turn i x))^2) * S x^(2*p) := by
  have h := sum_le_sum (s := univ) (fun i _ => step_coord S i p)
  rw [← mul_sum, sum_comm, sum_comm (s := (univ : Finset ι))] at h
  simp_rw [← sum_mul, hd, mul_assoc, ← pow_succ', ← mul_sum] at h
  exact h

def lin (a : ι → ℝ) (x : Sign ι) := ∑ i, bit x i * a i

def energy (a : ι → ℝ) := ∑ i, (a i)^2

omit [DecidableEq ι] in
theorem energy_nonneg (a : ι → ℝ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _

theorem lin_turn (a : ι → ℝ) (x : Sign ι) (i : ι) :
    lin a x - lin a (turn i x) = 2 * (bit x i * a i) := by
  unfold lin
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [bit_turn]
    ring
  · intro j _ h
    rw [bit_turn_ne x h, sub_self]
  · simp

theorem lin_moment (a : ι → ℝ) (p : ℕ) :
    ∑ x, (lin a x)^(2*p) ≤ (Fintype.card (Sign ι) : ℝ) * (4 * p * energy a)^p := by
  have ea := energy_nonneg a
  induction p with
  | zero => simp
  | succ p ih =>
    have h := step (lin a) 2 (fun x => by simp_rw [lin_turn, ← mul_sum]; rfl) p
    have d (x : Sign ι) : ∑ i, (lin a x - lin a (turn i x))^2 = 4 * energy a := by
      simp [lin_turn, mul_pow, energy, mul_sum]
      norm_num
    simp_rw [d, mul_assoc, ← mul_sum] at h
    push_cast
    have u := ih.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (p:ℝ) * energy a)
        (show 4 * (p:ℝ) * energy a ≤ 4 * (p+1:ℝ) * energy a by linarith) p)
      (Nat.cast_nonneg _))
    rw [pow_succ]
    have v := mul_le_mul_of_nonneg_left u (show 0 ≤ (2*(p:ℝ)+1) * 4 * energy a by positivity)
    have w : 0 ≤ (Fintype.card (Sign ι) : ℝ) * (4 * (p+1:ℝ) * energy a)^p * energy a :=
      by positivity
    linarith


/-- Transfer the linear moment estimate to a mixed term, by splitting at a
multiple of the comparison variable. -/
private theorem mix (a : ι → ℝ) (S : Sign ι → ℝ) (p : ℕ) {B : ℝ} (hB : 0 < B) :
    B * (∑ x, (lin a x)^2 * S x^(2*p)) ≤
      (4 * (p+1:ℝ) * energy a) *
        ((∑ x, S x^(2*(p+1))) + Fintype.card (Sign ι) * B^(p+1)) := by
  have ea := energy_nonneg a
  rcases ea.eq_or_lt with h | h
  · have z : ∀ i, a i = 0 := by
      intro i
      have hz : (a i)^2 ≤ energy a :=
        single_le_sum (f := fun j => (a j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp [lin, z, ← h]
  let A := 4 * (p+1:ℝ) * energy a
  have hA : 0 < A := by unfold A; positivity
  have aux (x : Sign ι) :
      A^p * (B * ((lin a x)^2 * S x^(2*p))) ≤
      A^p * (A * S x^(2*(p+1))) + B^(p+1) * (lin a x)^(2*(p+1)) := by
    rw [pow_mul, pow_mul, pow_mul, pow_succ _ p, pow_succ _ p, pow_succ _ p]
    rcases le_total (B * (lin a x)^2) (A * S x^2) with h₁ | h₁
    · have h₂ := mul_le_mul_of_nonneg_left h₁
        (show 0 ≤ A^p * (S x^2)^p by positivity)
      exact le_add_of_le_of_nonneg (by linarith) (by positivity)
    · have h₂ := pow_le_pow_left₀ (by positivity) h₁ p
      rw [mul_pow A _ p, mul_pow B _ p] at h₂
      have h₃ := mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ B * (lin a x)^2 by positivity)
      exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  have z := sum_le_sum (s := univ) (fun x _ => aux x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at z
  have lm : ∑ x, lin a x ^ (2 * (p + 1)) ≤ (Fintype.card (Sign ι) : ℝ) * A^(p+1) := by
    simpa only [A, Nat.cast_add, Nat.cast_one] using lin_moment a (p+1)
  apply le_of_mul_le_mul_left _ (pow_pos hA p)
  refine z.trans ?_
  change _ ≤ A^p * (A * _)
  have hh := mul_le_mul_of_nonneg_left lm (show 0 ≤ B^(p+1) by positivity)
  rw [pow_succ A] at hh
  linarith

def quad (a : ι → ι → ℝ) (x : Sign ι) := ∑ i, bit x i * lin (a i) x

def mass (a : ι → ι → ℝ) := ∑ i, energy (a i)

omit [DecidableEq ι] in
theorem mass_nonneg (a : ι → ι → ℝ) : 0 ≤ mass a :=
  sum_nonneg fun i _ => energy_nonneg (a i)

theorem quad_turn (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (hd : ∀ i, a i i = 0) (x : Sign ι) (i : ι) :
    quad a x - quad a (turn i x) = 4 * (bit x i * lin (a i) x) := by
  have h (j : ι) :
      bit x j * lin (a j) x - bit (turn i x) j * lin (a j) (turn i x) =
      2 * bit x i * (bit x j * a i j) +
      if j = i then 2 * bit x i * lin (a i) x else 0 := by
    by_cases e : j = i
    · subst j
      have d := lin_turn (a i) x i
      rw [hd, mul_zero, mul_zero, sub_eq_zero] at d
      rw [ite_eq_left rfl, bit_turn, hd, d]
      ring
    · rw [ite_eq_right e, bit_turn_ne x e, hs i j]
      linear_combination bit x j * lin_turn (a j) x i
  unfold quad
  rw [← sum_sub_distrib]
  simp_rw [h, sum_add_distrib, ← mul_sum]
  simp [lin]
  ring

/-- A dimension-free even moment estimate with linear dependence on the exponent. -/
theorem quad_moment (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (hd : ∀ i, a i i = 0) (p : ℕ) {B : ℝ} (hB : 0 < B)
    (h : 64 * (p:ℝ)^2 * mass a ≤ B) :
    ∑ x, quad a x ^ (2*p) ≤ Fintype.card (Sign ι) * B^p := by
  cases p with
  | zero => simp
  | succ p =>
    let S := quad a
    let C := (Fintype.card (Sign ι) : ℝ)
    have D (x : Sign ι) : ∑ i, (S x - S (turn i x)) = 4 * S x := by
      simp only [S, quad_turn a hs hd, ← mul_sum]
      rfl
    have d (i : ι) (x : Sign ι) : (S x - S (turn i x))^2 = 16 * (lin (a i) x)^2 := by
      rw [quad_turn a hs hd, mul_pow, mul_pow, bit_sq, one_mul]
      norm_num
    have z := step S 4 D p
    simp_rw [d, ← mul_sum] at z
    have zz : 4 * (∑ x, S x ^ (2 * (p+1))) ≤
        (2*(p:ℝ)+1)*16 * ∑ i, ∑ x, lin (a i) x ^ 2 * S x ^ (2*p) := by
      rw [sum_comm]
      simp_rw [← sum_mul]
      simpa only [mul_assoc, ← mul_sum] using z
    have u := sum_le_sum (s := univ) (fun i _ => mix (a i) S p hB)
    rw [← mul_sum, ← sum_mul, ← mul_sum] at u
    let X := ∑ x, S x ^ (2 * (p+1))
    let Y := C * B^(p+1)
    have h₁ : B * (4*X) ≤ (2*(p:ℝ)+1)*16 * (4 * (p+1:ℝ) * mass a * (X+Y)) := by
      refine (mul_le_mul_of_nonneg_left zz hB.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left u (by positivity)
    have ma := mass_nonneg a
    push_cast at h
    have h₂ : (2*(p:ℝ)+1)*16 * (4 * (p+1:ℝ) * mass a) ≤ 2 * B := by
      have h₃ : 0 ≤ (p+1:ℝ) * mass a := by positivity
      linarith
    have h₃ : 0 ≤ X + Y := by
      unfold X Y C
      apply add_nonneg _ (by positivity)
      exact sum_nonneg fun x _ => (even_two_mul _).pow_nonneg _
    change X ≤ Y
    apply le_of_mul_le_mul_left _ hB
    linarith [mul_le_mul_of_nonneg_right h₂ h₃]


/-- A bounded test function probes the tail of the quadratic form. The last term
is exponentially small in the free integer parameter `p`. -/
theorem quad_test (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (hd : ∀ i, a i i = 0) (p : ℕ) (hp : 0 < p) (K : ℝ)
    (hk : 0 < K) (hm : mass a ≤ K^2)
    (w : Sign ι → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    |∑ x, quad a x * w x| ≤ 16 * p * K *
        ((∑ x, w x) + Fintype.card (Sign ι) * (1/4:ℝ)^p) := by
  let R := 16 * (p:ℝ) * K
  have hR : 0 < R := by unfold R; positivity
  have hR' : 0 < R^(2*p) := by positivity
  have m : ∑ x, quad a x ^ (2*p) ≤
      Fintype.card (Sign ι) * ((1/4:ℝ)^p * R^(2*p)) := by
    rw [pow_mul R, ← mul_pow]
    apply quad_moment a hs hd p (by positivity)
    unfold R
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg (p:ℝ))]
  have aux (x : Sign ι) :
      |quad a x * w x| * R^(2*p) ≤ R * (w x * R^(2*p) + quad a x ^ (2*p)) := by
    obtain ⟨h₀,h₁⟩ := hw x
    rw [abs_mul, abs_of_nonneg h₀, ← (even_two_mul p).pow_abs (quad a x), mul_add]
    rcases le_total |quad a x| R with h | h
    · exact le_add_of_le_of_nonneg (by rw [← mul_assoc]; gcongr) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ |quad a x| * R^(2*p) := by gcongr; exact mul_le_of_le_one_right (abs_nonneg _) h₁
        _ ≤ R * |quad a x|^(2*p) := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*p ≠ 0 by omega)
          rw [hn, pow_succ, pow_succ]
          have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le h n)
            (mul_nonneg hR.le (abs_nonneg (quad a x)))
          linarith
  apply le_of_mul_le_mul_right _ hR'
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hR'.le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun x _ => aux x)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul]
  change R * _ ≤ R * _ * _
  rw [mul_assoc R, add_mul, mul_assoc (Fintype.card (Sign ι) : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right m _) hR.le

end KacLandau.Cube
end

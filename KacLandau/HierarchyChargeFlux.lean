import KacLandau.HierarchyChargeShell

/-! # Boundary terms for the localized energy identity -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

def axis (i : Fin n) (j : Axis) : Config n := Pi.single i (basis j)

def shellTerm (γ : ℝ) (k : ℕ) (i : Fin n) (j l : Axis)
    (P : PDF Velocity) (g : Config n → ℝ) (x : Config n) :=
  energy k (g x) * aBar γ P.val (x i) j l *
    (dd (axis i j) (axis i l) (cutoff k) x +
      2 * dir (axis i j) (cutoff k) x * (dx l P.val (x i) / P (x i)))

def boundary (γ : ℝ) (k : ℕ) (P : PDF Velocity) (g : Config n → ℝ) :=
  ∑ i, ∑ j, ∑ l, ∫ x, shellTerm γ k i j l P g x ∂law n P.prob

theorem boundary_point (s : Slice γ M L P) (p : Profile P.val)
    (i : Fin n) (j l : Axis) {C : ℝ} (c : 0 ≤ C)
    (e : ∀ k x, |dir (axis i j) (cutoff k) x| ≤ radius k * C ∧
      |dd (axis i j) (axis i l) (cutoff k) x| ≤ radius k * C)
    (g : Config n → ℝ) (x : Config n) :
    |shellTerm γ k i j l P g x| ≤ √(radius k) * (2 * KacLandau.budget M L * C) *
      (g x ^ 2 + br (2*(γ+2)) (x i) + drag γ P l (x i) ^ 2) := by
  let r := radius k
  let z := x i
  let b := br (γ+2) z
  let y := dx l P.val z / P z
  let D := KacLandau.budget M L
  have dp : 0 < D := s.budget_pos
  have bp : 0 < b := br_pos _ _
  have rp : 0 < r := radius_pos k
  have eq : |drag γ P l z| = br (driftOrder γ) z * |y| := by
    rw [drag,abs_mul,abs_of_pos (br_pos _ _)]
  have q : b * |y| ≤ |drag γ P l z| := by
    rw [eq]
    exact mul_le_mul_of_nonneg_right (br_mono (le_max_right _ _) _) (abs_nonneg _)
  have a : |aBar γ P.val z j l * (dd (axis i j) (axis i l) (cutoff k) x +
      2 * dir (axis i j) (cutoff k) x * y)| ≤
      D * (r * C) * (b + 2 * |drag γ P l z|) := by
    rw [abs_mul]
    have t := abs_add_le (dd (axis i j) (axis i l) (cutoff k) x)
      (2 * dir (axis i j) (cutoff k) x * y)
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)] at t
    refine (mul_le_mul (s.A_le p z j l) (t.trans (add_le_add (e k x).2
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e k x).1 zero_le_two)
        (abs_nonneg _)))) (abs_nonneg _) (mul_nonneg dp.le bp.le)).trans ?_
    change D * b * (r*C + 2*(r*C)*|y|) ≤ _
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ D*(r*C) by positivity)]
  have u : |g x| * (b + 2 * |drag γ P l z|) ≤
      2 * (g x ^ 2 + b ^ 2 + drag γ P l z ^ 2) := by
    nlinarith [sq_nonneg (|g x| - b),sq_nonneg (|g x| - |drag γ P l z|),
      sq_abs (g x),sq_abs (drag γ P l z)]
  have y' : energy k (g x) * r ≤ √r * |g x| := by
    have d := mul_le_mul_of_nonneg_left (scaled_le k (g x)) (Real.sqrt_nonneg r)
    rw [← mul_assoc, Real.mul_self_sqrt rp.le,mul_comm] at d
    exact d
  rw [shellTerm,mul_assoc,abs_mul,abs_of_nonneg (energy_nn _ _),← br_sq]
  refine (mul_le_mul_of_nonneg_left a (energy_nn _ _)).trans ?_
  change energy k (g x) * (D * (r * C) * (b + 2 * |drag γ P l z|)) ≤
    √r * (2*D*C) * (g x ^ 2 + b ^ 2 + drag γ P l z ^ 2)
  linarith only [mul_le_mul_of_nonneg_right y'
    (show 0 ≤ D*C*(b + 2 * |drag γ P l z|) by positivity),
    mul_le_mul_of_nonneg_left u (show 0 ≤ √r * D * C by positivity)]

end KacLandau.Hierarchy.Exchange
end

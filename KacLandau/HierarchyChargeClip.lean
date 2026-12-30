import KacLandau.HierarchyChargeMarginal

/-! # Smooth convex truncations of one half of the squared norm -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

def den (k : ℕ) (x : ℝ) := √(1 + radius k * x^2)
def energy (k : ℕ) (x : ℝ) := x^2 / (1 + den k x)
def slope (k : ℕ) (x : ℝ) := x / den k x
def curve (k : ℕ) (x : ℝ) := 1 / den k x ^ 3

theorem den_ge (k : ℕ) (x : ℝ) : 1 ≤ den k x :=
  Real.one_le_sqrt.mpr (by have p := radius_pos k; exact le_add_of_nonneg_right (by positivity))

theorem den_sq (k : ℕ) (x : ℝ) : den k x ^ 2 = 1 + radius k * x^2 := by
  have p := radius_pos k
  exact Real.sq_sqrt (by positivity)

theorem den_diff (k : ℕ) (x : ℝ) :
    HasDerivAt (den k) (radius k * x / den k x) x := by
  have p := radius_pos k
  have d := ((((hasDerivAt_id' x).pow 2).const_mul (radius k)).const_add 1).sqrt
    (by simp; positivity)
  convert d using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,den]
  ring

theorem energy_diff (k : ℕ) (x : ℝ) : HasDerivAt (energy k) (slope k x) x := by
  have a := zero_lt_one.trans_le (den_ge k x)
  convert ((hasDerivAt_id' x).pow 2).div ((den_diff k x).const_add 1) (by positivity) using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,slope]
  field_simp
  nlinarith only [congrArg (fun t => t * x) (den_sq k x)]

theorem slope_diff (k : ℕ) (x : ℝ) : HasDerivAt (slope k) (curve k x) x := by
  have a := zero_lt_one.trans_le (den_ge k x)
  convert (hasDerivAt_id' x).div (den_diff k x) a.ne' using 1 <;> try rfl
  unfold curve
  field_simp
  linarith [den_sq k x]

theorem energy_nn (k : ℕ) (x : ℝ) : 0 ≤ energy k x := by
  have a := den_ge k x
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem scaled_le (k : ℕ) (x : ℝ) : √(radius k) * energy k x ≤ |x| := by
  have p := radius_pos k
  have h := den_ge k x
  have b : √(radius k) * |x| ≤ den k x := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul p.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  rw [energy,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1 + den k x)]
  nlinarith [mul_le_mul_of_nonneg_right b (abs_nonneg x),sq_abs x,
    congrArg (fun t => √(radius k) * t) (sq_abs x),abs_nonneg x]

def test (k : ℕ) (u : Config n → ℝ) (x : Config n) := cutoff k x * slope k (u x)

theorem clip_le (k : ℕ) (u : Config n → ℝ) (x : Config n) : |test k u x| ≤ |u x| := by
  have p := zero_lt_one.trans_le (den_ge k (u x))
  rw [test,abs_mul,slope,abs_div,abs_of_pos (zero_lt_one.trans_le (den_ge k _)),
    abs_of_nonneg (show 0 ≤ cutoff k x from shellCut_nn _ _)]
  exact (mul_le_of_le_one_left (by positivity) (shellCut_le _ _)).trans
    (div_le_self (abs_nonneg _) (den_ge k _))

end KacLandau.Hierarchy.Exchange
end

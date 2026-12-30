import KacLandau.HierarchyDirectTruncate

/-! # Summable error from differentiating the spatial cutoff -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}

def side (i : Fin n) (j : Axis) := (rescaled (axis i j) (axis i j)).choose
def price (i : Fin n) (M L : ℝ) :=
  ∑ j, ∑ l, KacLandau.budget M L * (side i j * side i l)
def expense (n : ℕ) (M L : ℝ) := ∑ i : Fin n, price i M L * L

theorem side_nn (i : Fin n) (j : Axis) : 0 ≤ side i j :=
  (rescaled (axis i j) (axis i j)).choose_spec.1

theorem price_nn (s : Slice γ M L P) (i : Fin n) : 0 ≤ price i M L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg s.budget_pos.le (mul_nonneg (side_nn _ _) (side_nn _ _))

theorem clip_sq (k : ℕ) (t : ℝ) : slope k t ^ 2 * radius k ≤ 1 := by
  have p := radius_pos k
  rw [slope,div_pow,den,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_one (by positivity)]
  rw [mul_comm]
  exact le_add_of_nonneg_left zero_le_one

theorem charge_control (p : Spatial γ P.val) (s : Slice γ M L P)
    (i : Fin n) (k : ℕ) (t : ℝ) (x : Config n) :
    slope k t ^ 2 * cost γ P (cutoff k) i x ≤
      radius k * price i M L * br (γ+2) (x i) := by
  simp only [cost,form,contract,KacLandau.outer,price,mul_sum,sum_mul]
  refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  have d (j : Axis) : |spatialGradient (cutoff k) i x j| ≤ radius k * side i j :=
    ((rescaled (axis i j) (axis i j)).choose_spec.2 k x).1
  have g := radius_pos k
  have a := s.budget_pos
  have u := br_pos (γ+2) (x i)
  have w := side_nn i j
  have z := side_nn i l
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b := _) (c := KacLandau.budget M L * br (γ+2) (x i) * ((radius k * side i j)*(radius k * side i l))) ?_) (sq_nonneg (slope k t))).trans ?_
  · rw [abs_mul,abs_mul]
    exact mul_le_mul (s.A_le p.toProfile (x i) j l)
      (mul_le_mul (d j) (d l) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  calc
    _ = (slope k t ^ 2 * radius k) *
        (radius k * (KacLandau.budget M L * (side i j * side i l)) * br (γ+2) (x i)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (clip_sq k t)

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

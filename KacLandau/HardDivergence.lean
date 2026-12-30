import KacLandau.HardFlux
import KacLandau.BarrierOperator

/-! # The ordered pair divergence in Appendix A -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open Finset Barrier Appendix
variable {n : ℕ} {ε : ℝ} {φ : Config n → ℝ}

/-- The component along axis a of the flux of the ordered pair i,j.
The symmetric matrix is written with its contracted index first. -/
def flux (γ ε : ℝ) (i j : Fin n) (φ : Config n → ℝ) (a : Axis) (x : Config n) :=
  ∑ b, entry γ ε b a (x i - x j) * relGrad i j φ x b

/-- Apply the relative divergence before summing the ordered pairs. -/
def divergenceForm (γ ε : ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => (∑ i, ∑ j, ∑ a, dir (kick i j (basis a)) (flux γ ε i j φ a) x) /
    (2 * (n:ℝ)) + ε * laplacian φ x

private theorem pair_entry (γ : ℝ) (p : 0 < ε) {i j : Fin n} (h : i ≠ j)
    (a b : Axis) (x : Config n) :
    dir (kick i j (basis a)) (fun y => entry γ ε b a (y i - y j)) x =
      2 * dx a (entry γ ε b a) (x i - x j) := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Velocity) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Velocity) j
  have k : L (kick i j (basis a)) = (2:ℝ) • basis a := by
    change kick i j (basis a) i - kick i j (basis a) j = _
    rw [kick_left _ _ _ h,kick_right _ _ _ h,sub_neg_eq_add,two_smul]
  change dir (kick i j (basis a)) (fun y => entry γ ε b a (L y)) x = _
  rw [dir_comp _ _ L (fun _ => L.hasFDerivAt) (entry_diff γ p b a),k,dir,map_smul,smul_eq_mul]
  rfl

private theorem flux_dir (γ : ℝ) (p : 0 < ε) {i j : Fin n} (h : i ≠ j)
    (d : ContDiff ℝ 2 φ) (a : Axis) (x : Config n) :
    dir (kick i j (basis a)) (flux γ ε i j φ a) x =
      ∑ b, (entry γ ε b a (x i - x j) * relHess i j φ x a b +
        relGrad i j φ x b * (2 * dx a (entry γ ε b a) (x i - x j))) := by
  let A (b : Axis) (y : Config n) := entry γ ε b a (y i - y j)
  let D (b : Axis) := dir (kick i j (basis b)) φ
  have u (b) : Differentiable ℝ (A b) :=
    (entry_diff γ p _ _).comp (show Differentiable ℝ (fun y : Config n => y i - y j) by fun_prop)
  have v (b) : Differentiable ℝ (D b) := (dir_d _ d).differentiable (by decide)
  change fderiv ℝ (fun y => ∑ b, A b y * D b y) x (kick i j (basis a)) = _
  rw [fderiv_fun_sum (A := fun b y => A b y * D b y)
    (fun b _ => ((u b).mul (v b)) x),_root_.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [← dir,dir_mul _ _ (u b) (v b)]
  unfold A D
  rw [pair_entry γ p h,dir_dir _ _ _ d]
  rfl

theorem flux_div (γ : ℝ) (p : 0 < ε) (i j : Fin n)
    (d : ContDiff ℝ 2 φ) (x : Config n) :
    ∑ a, dir (kick i j (basis a)) (flux γ ε i j φ a) x =
      cutoffProfile (‖x i - x j‖/ε) *
        pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x) := by
  by_cases h : i = j
  · subst j
    simp [dir,profile_zero _ zero_le_one]
  let z := x i - x j
  let q := cutoffProfile (‖z‖ / ε)
  have r (a b) : entry γ ε b a z = q * diffusion γ z a b := by
    rw [entry,diffusion_symm]
  simp only [flux_dir γ p h d,sum_add_distrib,pairOp,mul_add]
  congr 1
  · unfold contract
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [← mul_assoc,r]
  rw [sum_comm]
  unfold dot
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum,← mul_sum,entry_div γ p]
  ring

/-- Pointwise equality on C² functions, including all collision diagonals. -/
theorem divergence_eq (γ : ℝ) (p : 0 < ε) (d : ContDiff ℝ 2 φ) :
    divergenceForm γ ε n φ = regularized γ ε cutoffProfile n φ := by
  funext x
  simp only [divergenceForm,flux_div γ p _ _ d,regularized]

end KacLandau.Hard
end

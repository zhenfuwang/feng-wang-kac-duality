import KacLandau.TestWeight
import KacLandau.PrintedFamily
import KacLandau.BarrierOperator

/-! # Divergence of the hard-truncated diffusion matrix -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Finset
variable {χ : ℝ → ℝ}
variable {ε : ℝ}

/-- Writing the radial multiplier as a function of squared distance lets
us use the chain rule at every relative velocity, including zero. -/
def cutWeight (γ ε : ℝ) (χ : ℝ → ℝ) (r : ℝ) := χ (Real.sqrt r / ε) * Real.sqrt r ^ γ

theorem cutWeight_diff (γ : ℝ) (p : 0 < ε) (c : Cut χ) : Differentiable ℝ (cutWeight γ ε χ) := by
  intro r
  rcases lt_or_ge r (ε^2) with h|h
  · apply (differentiableAt_const (x := r) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    have l : Real.sqrt u ≤ ε := (Real.sqrt_le_iff.mpr ⟨p.le,le_of_lt hu⟩)
    rw [cutWeight,c.zero _ ((div_le_one p).mpr l),zero_mul]
  have t := lt_of_lt_of_le (pow_pos p 2) h
  have a : DifferentiableAt ℝ Real.sqrt r := (differentiableAt_id (x := r)).sqrt t.ne'
  exact (((c.smooth.differentiable (by simp)) _).comp r (a.div_const ε)).mul
    (a.rpow_const (Or.inl (Real.sqrt_pos.mpr t).ne'))

def entry (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Axis) (v : Velocity) :=
  χ (‖v‖/ε) * diffusion γ v i j

theorem entry_eq (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Axis) :
    entry γ ε χ i j = fun v => cutWeight γ ε χ (kinetic v) * transverse v i j := by
  ext v
  rw [entry,diffusion,cutWeight,kinetic,Real.sqrt_sq (norm_nonneg v),mul_assoc]

theorem entry_diff (γ : ℝ) (p : 0 < ε) (c : Cut χ) (i j : Axis) :
    Differentiable ℝ (entry γ ε χ i j) := by
  rw [entry_eq]
  exact ((cutWeight_diff γ p c).comp kinetic_diff).mul (transverse_diff i j)

/-- All radial derivatives cancel because the diffusion matrix annihilates
the relative velocity. The remaining divergence is the truncated drift. -/
theorem entry_div (γ : ℝ) (p : 0 < ε) (c : Cut χ) (i : Axis) (v : Velocity) :
    ∑ j, dx j (entry γ ε χ i j) v = χ (‖v‖/ε) * drift γ v i := by
  let W := cutWeight γ ε χ
  have d : Differentiable ℝ W := cutWeight_diff γ p c
  have a (j : Axis) : dx j (entry γ ε χ i j) v =
      W (kinetic v) * dx j (fun y => transverse y i j) v +
        (2 * deriv W (kinetic v)) * (v j * transverse v i j) := by
    rw [entry_eq,dx_mul _ _ (f := fun y => W (kinetic y)) (d.comp kinetic_diff)
      (transverse_diff i j),dx_comp_scalar (d _).hasDerivAt kinetic_diff,dx_kinetic]
    ring
  simp only [a,sum_add_distrib,← mul_sum,div_transverse,transverse_null,mul_zero,add_zero]
  unfold W
  rw [cutWeight,kinetic,Real.sqrt_sq (norm_nonneg _),drift]
  ring


open Barrier
variable {n : ℕ} {ε : ℝ} {φ : Config n → ℝ}

/-- The component along axis a of the flux of the ordered pair i,j.
The symmetric matrix is written with its contracted index first. -/
def flux (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Fin n) (φ : Config n → ℝ) (a : Axis) (x : Config n) :=
  ∑ b, entry γ ε χ b a (x i - x j) * relGrad i j φ x b

/-- Apply the relative divergence before summing the ordered pairs. -/
def divergenceForm (γ ε : ℝ) (χ : ℝ → ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => (∑ i, ∑ j, ∑ a, dir (kick i j (basis a)) (flux γ ε χ i j φ a) x) /
    (2 * (n:ℝ)) + ε * laplacian φ x

private theorem pair_entry (γ : ℝ) (p : 0 < ε) (c : Cut χ) {i j : Fin n} (h : i ≠ j)
    (a b : Axis) (x : Config n) :
    dir (kick i j (basis a)) (fun y => entry γ ε χ b a (y i - y j)) x =
      2 * dx a (entry γ ε χ b a) (x i - x j) := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Velocity) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Velocity) j
  have k : L (kick i j (basis a)) = (2:ℝ) • basis a := by
    change kick i j (basis a) i - kick i j (basis a) j = _
    rw [kick_left _ _ _ h,kick_right _ _ _ h,sub_neg_eq_add,two_smul]
  change dir (kick i j (basis a)) (fun y => entry γ ε χ b a (L y)) x = _
  rw [dir_comp _ _ L (fun _ => L.hasFDerivAt) (entry_diff γ p c b a),k,dir,map_smul,smul_eq_mul]
  rfl

private theorem flux_dir (γ : ℝ) (p : 0 < ε) (c : Cut χ) {i j : Fin n} (h : i ≠ j)
    (d : ContDiff ℝ 2 φ) (a : Axis) (x : Config n) :
    dir (kick i j (basis a)) (flux γ ε χ i j φ a) x =
      ∑ b, (entry γ ε χ b a (x i - x j) * relHess i j φ x a b +
        relGrad i j φ x b * (2 * dx a (entry γ ε χ b a) (x i - x j))) := by
  let A (b : Axis) (y : Config n) := entry γ ε χ b a (y i - y j)
  let D (b : Axis) := dir (kick i j (basis b)) φ
  have u (b) : Differentiable ℝ (A b) :=
    (entry_diff γ p c _ _).comp (show Differentiable ℝ (fun y : Config n => y i - y j) by fun_prop)
  have v (b) : Differentiable ℝ (D b) := (dir_d _ d).differentiable (by decide)
  change fderiv ℝ (fun y => ∑ b, A b y * D b y) x (kick i j (basis a)) = _
  rw [fderiv_fun_sum (A := fun b y => A b y * D b y)
    (fun b _ => ((u b).mul (v b)) x),_root_.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [← dir,dir_mul _ _ (u b) (v b)]
  unfold A D
  rw [pair_entry γ p c h,dir_dir _ _ _ d]
  rfl

theorem flux_div (γ : ℝ) (p : 0 < ε) (c : Cut χ) (i j : Fin n)
    (d : ContDiff ℝ 2 φ) (x : Config n) :
    ∑ a, dir (kick i j (basis a)) (flux γ ε χ i j φ a) x =
      χ (‖x i - x j‖/ε) *
        pairOp γ (x i - x j) (relGrad i j φ x) (relHess i j φ x) := by
  by_cases h : i = j
  · subst j
    simp [dir,c.zero _ zero_le_one]
  let z := x i - x j
  let q := χ (‖z‖ / ε)
  have r (a b) : entry γ ε χ b a z = q * diffusion γ z a b := by
    rw [entry,diffusion_symm]
  simp only [flux_dir γ p c h d,sum_add_distrib,pairOp,mul_add]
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
  rw [← mul_sum,← mul_sum,entry_div γ p c]
  ring

/-- Pointwise equality on C² functions, including all collision diagonals. -/
theorem divergence_eq (γ : ℝ) (p : 0 < ε) (c : Cut χ) (d : ContDiff ℝ 2 φ) :
    divergenceForm γ ε χ n φ = regularized γ ε χ n φ := by
  funext x
  simp only [divergenceForm,flux_div γ p c _ _ d,regularized]

/-- The physical evolution satisfies the full divergence equation,
including the collision diagonals, at every positive time. -/
theorem Flow.divergence {F : Path} {γ ε : ℝ} {χ : ℝ → ℝ} (f : Flow γ ε χ F)
    (s : 0 < ε) (c : Cut χ) (t : ℝ) (a : 0 < t) (x : Plane) :
    HasDerivAt (fun r => F r x) (divergenceForm γ ε χ 2 (F t) x) t := by
  rw [divergence_eq γ s c ((f.smooth t a.le).of_le (by simp))]
  exact (f.classical t).equation t (right_mem_Ioc.mpr a) x

end KacLandau.Appendix.Printed
end

import KacLandau.TestWeight
import KacLandau.HardRamp

/-! # Divergence of the hard-truncated diffusion matrix -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open Finset Appendix
variable {ε : ℝ}

/-- Writing the radial multiplier as a function of squared distance lets
us use the chain rule at every relative velocity, including zero. -/
def weight (γ ε r : ℝ) := cutoffProfile (Real.sqrt r / ε) * Real.sqrt r ^ γ

theorem weight_diff (γ : ℝ) (p : 0 < ε) : Differentiable ℝ (weight γ ε) := by
  intro r
  rcases lt_or_ge r (ε^2) with h|h
  · apply (differentiableAt_const (x := r) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    have l : Real.sqrt u ≤ ε := (Real.sqrt_le_iff.mpr ⟨p.le,le_of_lt hu⟩)
    rw [weight,profile_zero _ ((div_le_one p).mpr l),zero_mul]
  have t := lt_of_lt_of_le (pow_pos p 2) h
  have a : DifferentiableAt ℝ Real.sqrt r := (differentiableAt_id (x := r)).sqrt t.ne'
  exact (((profile_smooth.differentiable (by simp)) _).comp r (a.div_const ε)).mul
    (a.rpow_const (Or.inl (Real.sqrt_pos.mpr t).ne'))

def entry (γ ε : ℝ) (i j : Axis) (v : Velocity) :=
  cutoffProfile (‖v‖/ε) * diffusion γ v i j

theorem entry_eq (γ ε : ℝ) (i j : Axis) :
    entry γ ε i j = fun v => weight γ ε (kinetic v) * transverse v i j := by
  ext v
  rw [entry,diffusion,weight,kinetic,Real.sqrt_sq (norm_nonneg v),mul_assoc]

theorem entry_diff (γ : ℝ) (p : 0 < ε) (i j : Axis) :
    Differentiable ℝ (entry γ ε i j) := by
  rw [entry_eq]
  exact ((weight_diff γ p).comp kinetic_diff).mul (transverse_diff i j)

/-- All radial derivatives cancel because the diffusion matrix annihilates
the relative velocity. The remaining divergence is the truncated drift. -/
theorem entry_div (γ : ℝ) (p : 0 < ε) (i : Axis) (v : Velocity) :
    ∑ j, dx j (entry γ ε i j) v = cutoffProfile (‖v‖/ε) * drift γ v i := by
  let W := weight γ ε
  have d : Differentiable ℝ W := weight_diff γ p
  have a (j : Axis) : dx j (entry γ ε i j) v =
      W (kinetic v) * dx j (fun y => transverse y i j) v +
        (2 * deriv W (kinetic v)) * (v j * transverse v i j) := by
    rw [entry_eq,dx_mul _ _ (f := fun y => W (kinetic y)) (d.comp kinetic_diff)
      (transverse_diff i j),dx_comp_scalar (d _).hasDerivAt kinetic_diff,dx_kinetic]
    ring
  simp only [a,sum_add_distrib,← mul_sum,div_transverse,transverse_null,mul_zero,add_zero]
  unfold W
  rw [weight,kinetic,Real.sqrt_sq (norm_nonneg _),drift]
  ring

end KacLandau.Hard
end

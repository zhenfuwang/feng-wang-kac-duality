import KacLandau.JointFisherMaxwell
import KacLandau.PolynomialOrbit

/-! # Coordinate formulas for the full Cartesian divergence and energy -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open MaxwellMolecules

theorem trace_sum (A : Config n →ₗ[ℝ] Config n) :
    LinearMap.trace ℝ (Config n) A = ∑ i, coord i (A (unit i)) := by
  let R (i : Index n) := (coord i).toLinearMap.smulRight (A (unit i))
  have e : A = ∑ i, R i := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply,← congrArg A (expansion x),map_sum]
    simp only [R,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,map_smul]
  calc
    _ = LinearMap.trace ℝ (Config n) (∑ i, R i) := congrArg _ e
    _ = _ := by simp only [R,map_sum,LinearMap.trace_smulRight,ContinuousLinearMap.coe_coe]

theorem div_sum (v : Field n) (x : Config n) :
    div v x = ∑ i, fderiv ℝ (coord i ∘ v.val) x (unit i) := by
  rw [div,trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [((coord i).hasFDerivAt.comp x
    (v.smooth.differentiable (by decide) x).hasFDerivAt).fderiv]
  rfl

theorem energy_sum (x : Config n) : energy x = ∑ i, (coord i x)^2 := by
  rw [energy,total,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change ‖x i‖^2 = ∑ a, (x i a)^2
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [sq]

def derivative (P : PDF (Config n)) (i : Index n) (x : Config n) :=
  fderiv ℝ P.val x (unit i)

theorem partial_zero (P : PDF (Config n)) {x : Config n} (h : P x = 0) (i : Index n) :
    derivative P i x = 0 := by
  have m : IsLocalMin P.val x := Eventually.of_forall fun y => h.le.trans (P.nonneg y)
  rw [derivative,m.fderiv_eq_zero]
  rfl

theorem partial_cont (h : ContDiff ℝ 1 P.val) (i : Index n) : Continuous (derivative P i) :=
  (h.continuous_fderiv (by decide)).clm_apply continuous_const

theorem partial_smooth (h : ContDiff ℝ 2 P.val) (i : Index n) : ContDiff ℝ 1 (derivative P i) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

end JointFisher

end KacLandau
end

import KacLandau.JointFisherCenterExact

/-! # Projection of a finite joint Fisher score onto translations -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open scoped RealInnerProductSpace
variable {u : Velocity}

def Probe.vector (v : Probe u n) : Field n where
  val x := v.test x • shift n u
  smooth := v.ok.smooth.smul contDiff_const
  support := v.ok.support.smul_right

theorem Probe.vector_div (v : Probe u n) (x) : div v.vector x = v.slope x := by
  rw [div,← v.ok.applied]
  change LinearMap.trace ℝ (Config n)
    (fderiv ℝ (fun y => v.test y • shift n u) x).toLinearMap = _
  rw [((v.ok.smooth.differentiable (by decide) x).hasFDerivAt.smul_const _).fderiv]
  exact LinearMap.trace_smulRight (fderiv ℝ v.test x).toLinearMap _

def project (u : Velocity) (w : Scores P) : ScalarScore P :=
  ((Lp.memLp w).inner_const (𝕜 := ℝ) (flatten (shift n u))).toLp _

theorem project_ae (u : Velocity) (w : Scores P) :
    ∀ᵐ x ∂P.prob, project u w x = ⟪w x, flatten (shift n u)⟫ :=
  ((Lp.memLp w).inner_const (𝕜 := ℝ) (flatten (shift n u))).coeFn_toLp

theorem projected (u : Velocity) {w : Scores P} (d : WeakScore P w) : IsScore P u (project u w) := by
  intro v
  have e := d v.vector
  rw [L2.inner_def,Field.average] at e
  simp_rw [v.vector_div] at e
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [v.vector.image_ae P,v.image_ae P,project_ae u w] with x a b c
  rw [a,b,c]
  simp [Probe.vector,real_inner_smul_right]

theorem projection_formula (u : Velocity) {w : Scores P} (d : WeakScore P w) :
    P.shiftFisher u = ENNReal.ofReal (∫ x, ⟪w x, flatten (shift n u)⟫^2 ∂P.prob) := by
  rw [(projected u d).eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [project_ae u w] with x a
  rw [a]

end JointFisher.Center

end KacLandau
end

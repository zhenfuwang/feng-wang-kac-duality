import KacLandau.SDEApproxInvariant

/-!
# Localized second characteristics of the limiting process

Each mixed coordinate product has the drift dictated by the independent
edge noises. This identifies the covariance term without claiming a
representation theorem for continuous local martingales.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open KacLandau.MaxwellMolecules
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

def covariance (γ : ℝ) (i j : Index n) (x : Config n) :=
  ∑ e ∈ edges n, ∑ r, coord i (noise γ x e r) * coord j (noise γ x e r)

theorem product_generator (γ : ℝ) (i j : Index n) (x : Config n) :
    generator γ n (fun y => coord i y * coord j y) x =
      coord i x * coord j (field γ x) + coord j x * coord i (field γ x) +
        covariance γ i j x := by
  have e : fderiv ℝ (fun y => coord i y * coord j y) =
      fun y => coord i y • coord j + coord j y • coord i := by
    funext y
    rw [fderiv_fun_mul (coord i).differentiableAt (coord j).differentiableAt]
    simp
  have d := (((coord i).hasFDerivAt (x := x)).smul_const (coord j)).add
    (((coord j).hasFDerivAt (x := x)).smul_const (coord i))
  erw [generator,e,d.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,smul_eq_mul,covariance,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun r _ => ?_)
  refine sum_congr rfl fun u _ => ?_
  ring

theorem PathSolution.localized (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {f : Config n → ℝ} (d : ContDiff ℝ 2 f)
    (k : ℕ) {s t : ℝ} (p : 0 ≤ s) (l : s ≤ t)
    (w : Test (Trajectory n)) (c : Continuous w.val) (r : Before s w) :
    (∫ q, shellCut k (version 0 q) * (f (version t q) - f (version s q)) * w q
      ∂(Q : Measure (Trajectory n))) =
      ∫ u in Ioc s t, ∫ q, shellCut k (version 0 q) * generator γ n f (version u q) * w q
        ∂(Q : Measure (Trajectory n)) := by
  have g := (a.martingale b h lo hi s t p l w c r (shellCut k * f)
    ((shellCut_smooth k).mul d) (shellCut_support k).mul_right).2
  refine Eq.trans ?_ (g.trans ?_)
  · apply integral_congr_ae
    filter_upwards [a.version_eq t,a.version_eq s] with q u v
    rw [← u,← v,Pi.mul_apply,Pi.mul_apply,shellCut,shellCut,shellCut,
      (version_conserves q t).1,(version_conserves q s).1,mul_sub]
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    apply integral_congr_ae
    filter_upwards [a.version_eq u] with q v
    rw [← v,generator_eq_master,shellCut_mul γ k d,Pi.mul_apply,
      ← generator_eq_master,shellCut,shellCut,(version_conserves q u).1]

theorem PathSolution.particle_covariance (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (i j : Index n) (k : ℕ) {s t : ℝ} (p : 0 ≤ s) (l : s ≤ t)
    (w : Test (Trajectory n)) (c : Continuous w.val) (r : Before s w) :
    (∫ q, shellCut k (version 0 q) *
      (coord i (version t q) * coord j (version t q) -
       coord i (version s q) * coord j (version s q)) * w q
      ∂(Q : Measure (Trajectory n))) =
      ∫ u in Ioc s t, ∫ q, shellCut k (version 0 q) *
        (coord i (version u q) * coord j (field γ (version u q)) +
         coord j (version u q) * coord i (field γ (version u q)) +
          covariance γ i j (version u q)) * w q ∂(Q : Measure (Trajectory n)) := by
  have d : ContDiff ℝ 2 (fun y => coord i y * coord j y) :=
    (coord i).contDiff.mul (coord j).contDiff
  simpa only [product_generator] using a.localized b h lo hi d k p l w c r

end KacLandau.SDE.Approx
end

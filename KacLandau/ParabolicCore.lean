import KacLandau.ParabolicBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The smooth compact test space is invariant under the regularized generator -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Barrier
variable {n : ℕ} {γ ε : ℝ} {χ : ℝ → ℝ} {f : Config n → ℝ}

theorem smooth_rate (γ : ℝ) (p : 0 < ε) (c : ContDiff ℝ ∞ χ)
    (z : ∀ r ≤ 1, χ r = 0) (l : Label n) : ContDiff ℝ ∞ (rate γ ε χ l) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have u : ContDiff ℝ ∞ (rel l) := by unfold rel; fun_prop
  by_cases e : rel l x = 0
  · have a : ‖rel l x‖ < ε := by simpa only [e,norm_zero]
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(rel_cont l).norm.continuousAt.eventually (gt_mem_nhds a)] with y hy
    rw [rate,z _ ((div_le_one p).mpr (le_of_lt hy)),zero_mul,zero_div]
  have v := u.contDiffAt.norm ℝ e
  exact ((c.contDiffAt.comp x (v.div_const ε)).mul
    (v.rpow_const_of_ne (norm_ne_zero_iff.mpr e))).div_const _

theorem smooth_angular (d : ContDiff ℝ ∞ f) (l : Label n) :
    ContDiff ℝ ∞ (angular l f) := by
  rw [show angular l f = curvature l f from funext fun y =>
    angular_eq l f y (d.of_le (by norm_cast))]
  have u : ContDiff ℝ ∞ (rel l) := by unfold rel; fun_prop
  have v : ContDiff ℝ ∞ (firstV l) :=
    (kick _ _).contDiff.comp (((spinCLM l.2.2.1 l.2.2.2).contDiff.comp u).const_smul (1/2:ℝ))
  have w : ContDiff ℝ ∞ (secondV l) :=
    (kick _ _).contDiff.comp (((spinCLM l.2.2.1 l.2.2.2).contDiff.comp
      ((spinCLM l.2.2.1 l.2.2.2).contDiff.comp u)).const_smul (1/2:ℝ))
  have a := d.fderiv_right (m := ∞) le_rfl
  have b := a.fderiv_right (m := ∞) le_rfl
  exact ((b.clm_apply v).clm_apply v).add (a.clm_apply w)

theorem regularized_smooth (γ : ℝ) (p : 0 < ε) (c : ContDiff ℝ ∞ χ)
    (z : ∀ r ≤ 1, χ r = 0) (d : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (regularized γ ε χ n f) := by
  have eq : regularized γ ε χ n f = fun x =>
      (∑ l, rate γ ε χ l x * angular l f x) + ε * laplacian f x := by
    ext x
    rw [regularized_angular _ _ _ (d.of_le (by norm_cast))]
    simp only [rate,div_mul_eq_mul_div,mul_assoc]
  rw [eq]
  have b := (d.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl
  exact (ContDiff.sum fun l _ => (smooth_rate γ p c z l).mul (smooth_angular d l)).add
    (contDiff_const.mul (ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
      (b.clm_apply contDiff_const).clm_apply contDiff_const))

theorem regularized_compact (γ ε : ℝ) (χ : ℝ → ℝ)
    (d : ContDiff ℝ 2 f) (k : HasCompactSupport f) :
    HasCompactSupport (regularized γ ε χ n f) := by
  refine HasCompactSupport.intro k.isCompact fun y h => ?_
  have e : fderiv ℝ (fderiv ℝ f) y = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hx)))
  rw [regularized_angular _ _ _ d]
  simp [laplacian,e,fun l => angular_zero l d h]

end KacLandau.Barrier
end

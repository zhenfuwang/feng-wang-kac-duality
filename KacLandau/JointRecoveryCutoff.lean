import KacLandau.JointRecoveryLimit

/-! # Joint Fisher cost of a squared energy cutoff -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


variable {C : ℝ}

def cutField (m : ℕ) (v : Field n) : Field n where
  val x := ((1+radius m)⁻¹ * Barrier.cutoff m x ^ 2) • v.val x
  smooth := (contDiff_const.mul (((cutoff_smooth m).of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).pow 2)).smul v.smooth
  support := HasCompactSupport.smul_left (f := fun x : Config n =>
    (1+radius m)⁻¹ * Barrier.cutoff m x ^ 2) v.support

theorem cut_div (m : ℕ) (v : Field n) (x : Config n) :
    div (cutField m v) x = (1+radius m)⁻¹ * (Barrier.cutoff m x ^ 2 * div v x +
      2*Barrier.cutoff m x * fderiv ℝ (Barrier.cutoff m) x (v.val x)) := by
  have q := (cutoff_smooth (n := n) m).differentiable (by decide) x
  have d := v.smooth.differentiable (by decide) x
  simp only [div,cutField]
  rw [fderiv_fun_smul (c := fun y => (1+radius m)⁻¹ * Barrier.cutoff m y ^ 2) (differentiableAt_const _ |>.mul (q.pow 2)) d]
  change LinearMap.trace ℝ (Config n) ((((1+radius m)⁻¹ * Barrier.cutoff m x ^ 2) • (fderiv ℝ v.val x).toLinearMap) +
    (fderiv ℝ (fun y => (1+radius m)⁻¹ * Barrier.cutoff m y ^ 2) x).toLinearMap.smulRight (v.val x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  simp only [fderiv_fun_mul (d := fun z => Barrier.cutoff m z ^ 2) (differentiableAt_const ((1+radius m)⁻¹)) (q.pow 2),fderiv_fun_pow _ q,
    fderiv_fun_const,ContinuousLinearMap.coe_coe,
    smul_eq_mul]
  norm_num
  ring

def GradientBound (n : ℕ) (C : ℝ) :=
  ∀ m (x y : Config n), |fderiv ℝ (Barrier.cutoff m) x y| ≤ radius m * C * ‖y‖

theorem gradient_bound (n) : ∃ C, GradientBound n C := by
  obtain ⟨C,b⟩ := (cb_of_compact (shellCut_smooth (n := n) 0) (shellCut_support 0)).first
  refine ⟨C,fun m x y => ?_⟩
  let A := radius m • ContinuousLinearMap.id ℝ (Config n)
  have e : Barrier.cutoff m = (shellCut 0 : Config n → ℝ) ∘ A := rfl
  rw [e,fderiv_comp _ ((shellCut_smooth 0).differentiable (by decide) _)
    (A.differentiable _),A.fderiv,ContinuousLinearMap.comp_apply]
  change |fderiv ℝ (shellCut 0) (A x) (radius m • y)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (radius_pos _),mul_assoc,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)))) (radius_pos m).le

theorem cost_bound {x d b u E : ℝ} (e : ε ∈ Ioc (0:ℝ) 1) (a : x ∈ Icc (0:ℝ) 1)
    (l : u^2 ≤ E) (h : |b| ≤ ε * C * u) :
    x^2 * (2*d-E) ≤ (1+ε) * (2*((1+ε)⁻¹ * (x^2*d+2*x*b)) -
      ((1+ε)⁻¹ * x^2)^2 * E) + 8*ε*C^2 := by
  have p := e.1
  have s : x^2 ≤ (1+ε)*(1-ε/2) := by nlinarith [a.1,a.2,e.2]
  have j : x^4 * E ≤ (1+ε)*(1-ε/2)*x^2*E := by
    linarith only [mul_le_mul_of_nonneg_right s (mul_nonneg (sq_nonneg x) ((sq_nonneg _).trans l))]
  have r : x^2*E*ε/2 + 4*x*b + 8*ε*C^2 ≥ 0 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 a.1,
      mul_nonneg p.le (sq_nonneg (x*u-4*C)),
      mul_le_mul_of_nonneg_left l (mul_nonneg (sq_nonneg x) p.le)]
  field_simp
  linarith only [j,mul_nonneg (show (0:ℝ) ≤ 1+ε by positivity) r]

theorem pointwise (m : ℕ) (h : GradientBound n C) (v : Field n) (x : Config n) :
    Barrier.cutoff m x ^ 2 * integrand v x ≤ (1+radius m) * integrand (cutField m v) x +
      8*radius m*C^2 := by
  rw [integrand,integrand,cut_div]
  simp only [cutField,Heat.energy_smul]
  exact cost_bound (radius_sizes.range m) ⟨shellCut_nn _ _,shellCut_le _ _⟩
    (norm_sq_le_energy (v.val x)) (h m x _)

end KacLandau.JointFisher.Recovery
end

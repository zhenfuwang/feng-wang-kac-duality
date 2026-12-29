import KacLandau.Kinematics
import KacLandau.AngularDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Chain rule for the collision paths and compactly supported tests -/

noncomputable section
open MeasureTheory Set
namespace KacLandau

variable {n : ℕ} (l : Label n) (φ : Config n → ℝ) (x : Config n)

def tangent (l : Label n) (φ : Config n → ℝ) (y : Config n) :=
  fderiv ℝ φ y (firstV l y)

def curvature (l : Label n) (φ : Config n → ℝ) (y : Config n) :=
  fderiv ℝ (fderiv ℝ φ) y (firstV l y) (firstV l y) + fderiv ℝ φ y (secondV l y)

theorem curvature_cont (d : ContDiff ℝ 2 φ) : Continuous (curvature l φ) := by
  have a := d.continuous_fderiv (by decide)
  have b := (d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  exact ((b.clm_apply (firstV_cont _)).clm_apply (firstV_cont _)).add
    (a.clm_apply (secondV_cont _))

theorem chain_twice (d : ContDiff ℝ 2 φ) :
    Twice (orbit l φ x) (orbit l (tangent l φ) x) (orbit l (curvature l φ) x) := by
  refine ⟨fun s => ?_,fun s => ?_,((curvature_cont l φ d).comp (hit_cont l x)).continuousAt⟩
  · exact (d.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (hit_deriv l x s)
  · have k := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
    exact ((k _).hasFDerivAt.comp_hasDerivAt s (hit_deriv l x s)).clm_apply
      (firstV_deriv l x s)

theorem angular_eq (d : ContDiff ℝ 2 φ) : angular l φ x = curvature l φ x := by
  rw [angular,(chain_twice l φ x d).eq,orbit,hit,collide_zero]

theorem curvature_bound {C : ℝ} (a : ‖fderiv ℝ φ x‖ ≤ C)
    (b : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C) :
    |curvature l φ x| ≤ C * (‖rel l x‖ + ‖rel l x‖ ^ 2) := by
  have nn := (norm_nonneg _).trans a
  rw [curvature,← Real.norm_eq_abs,mul_add,add_comm (C * _),sq,← mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((fderiv ℝ (fderiv ℝ φ) x).le_opNorm₂ _ _).trans ?_
    gcongr <;> exact firstV_norm _ _
  · exact ((fderiv ℝ φ x).le_opNorm_of_le (secondV_norm _ _)).trans
      (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem compact_scale_bound {E : Type*} [NormedAddCommGroup E] {g : Config n → E}
    (m : Continuous g) (k : HasCompactSupport g) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖g y‖ ≤ C / scale y ^ r := by
  have h : HasCompactSupport (fun y => scale y ^ r * ‖g y‖) := k.norm.mul_left
  obtain ⟨C,b⟩ := h.exists_bound_of_continuous ((scale_cont.pow _).mul m.norm)
  refine ⟨C,(norm_nonneg _).trans (b 0),fun y => ?_⟩
  rw [le_div_iff₀ (pow_pos (scale_pos _) _),mul_comm]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (b y))

theorem compact_orbit (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) : OrbitBound l φ := by
  obtain ⟨A,hA,h⟩ := compact_scale_bound (d.continuous_fderiv (by decide))
    (k.fderiv ℝ) (order n)
  obtain ⟨B,_,j⟩ := compact_scale_bound
    ((d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide))
    ((k.fderiv ℝ).fderiv ℝ) (order n)
  refine ⟨max A B,hA.trans (le_max_left _ _),fun y => ⟨_,_,chain_twice l φ y d,fun s => ?_⟩⟩
  have a (u : Config n) := div_le_div_of_nonneg_right (le_max_left A B)
    (pow_nonneg (scale_pos u).le (order n))
  have b (u : Config n) := div_le_div_of_nonneg_right (le_max_right A B)
    (pow_nonneg (scale_pos u).le (order n))
  simpa only [orbit,norm_rel_hit,scale,scale_hit_energy] using
    curvature_bound l φ (hit l s y) ((h _).trans (a _)) ((j _).trans (b _))

theorem collision_consistent {γ : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) (n : ℕ) :
    (collisions γ n).Consistent (master γ n) :=
  fun f d k => (domain_of_orbits a b (d.continuous.integrable_of_hasCompactSupport k)
    (fun l => compact_orbit l f d k)).valid

end KacLandau
end

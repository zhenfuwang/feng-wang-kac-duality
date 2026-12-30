import KacLandau.AppendixInitialLimit

/-! # The Coulomb generator in units of the cutoff radius -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.HardScale

open Barrier
variable {n : ℕ} {ε : ℝ} {φ : Config n → ℝ}

private theorem first_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Config n → F} (d : Differentiable ℝ g) (c : ℝ) (x : Config n) :
    fderiv ℝ (fun y => g (c • y)) x = c • fderiv ℝ g (c • x) := by
  refine ((d (c • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)).fderiv.trans ?_
  ext w
  simp

theorem laplacian_scale (d : ContDiff ℝ 2 φ) (c : ℝ) (x : Config n) :
    laplacian (fun y => φ (c • y)) x = c ^ 2 * laplacian φ (c • x) := by
  have f := d.differentiable (by decide)
  have g := (d.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have i : Differentiable ℝ (fun y => fderiv ℝ φ (c • y)) :=
    g.comp (differentiable_id.const_smul c)
  have e : fderiv ℝ (fun y => φ (c • y)) = fun y => c • fderiv ℝ φ (c • y) :=
    funext (first_scale f c)
  simp only [laplacian,e,fderiv_fun_const_smul (i x),first_scale g,_root_.smul_apply,
    smul_eq_mul,mul_sum,sq,mul_assoc]

/-- The binary collision map is linear, so a common dilation commutes with the orbit. -/
theorem angular_scale (l : Label n) (φ : Config n → ℝ) (c : ℝ) (x : Config n) :
    angular l (fun y => φ (c • y)) x = angular l φ (c • x) := by
  have e : orbit l (fun y => φ (c • y)) x = orbit l φ (c • x) := by
    funext t
    exact congrArg φ (map_smul (collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 t) c x).symm
  rw [angular,e,angular]

/-- In cutoff units the rotational generator is independent of ε.
The viscosity is still strictly positive for every positive ε. -/
def gen (ε : ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => regularized (-3) 1 Appendix.cutoffProfile n φ x - laplacian φ x +
    ε ^ 2 * laplacian φ x

theorem gen_angular (ε : ℝ) (d : ContDiff ℝ 2 φ) (x : Config n) :
    gen ε n φ x =
      (∑ l : Label n, Appendix.cutoffProfile ‖rel l x‖ *
        (‖rel l x‖ ^ (-3:ℝ) * angular l φ x) / n) + ε ^ 2 * laplacian φ x := by
  simp only [gen,regularized_angular _ _ _ d,div_one,one_mul,add_sub_cancel_right]

private theorem norm_rate (p : 0 < ε) (l : Label n) (x : Config n) :
    ‖rel l (ε⁻¹ • x)‖ = ‖rel l x‖ / ε ∧
    ‖rel l (ε⁻¹ • x)‖ ^ (-3:ℝ) = ε ^ 3 * ‖rel l x‖ ^ (-3:ℝ) := by
  have e : ‖rel l (ε⁻¹ • x)‖ = ‖rel l x‖ / ε := by
    simp only [rel, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le),
      div_eq_mul_inv, mul_comm]
  refine ⟨e,?_⟩
  rw [e, Real.rpow_neg (div_nonneg (norm_nonneg _) p.le),Real.rpow_neg (norm_nonneg _),
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,div_pow,
    inv_div,div_eq_mul_inv]

/-- Exact intertwining of the positive-viscosity Appendix A generator with
the operator in units of length ε and time ε³. -/
theorem regularized_scale (p : 0 < ε) (d : ContDiff ℝ 2 φ) (x : Config n) :
    ε ^ 3 * regularized (-3) ε Appendix.cutoffProfile n (fun y => φ (ε⁻¹ • y)) x =
      gen ε n φ (ε⁻¹ • x) := by
  have a : ContDiff ℝ 2 (fun y => φ (ε⁻¹ • y)) := d.comp (contDiff_id.const_smul ε⁻¹)
  rw [regularized_angular _ _ _ a,
    gen_angular _ d, mul_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro l _
    rw [(norm_rate p l x).2,(norm_rate p l x).1,angular_scale]
    ring
  rw [laplacian_scale d]
  field_simp

end KacLandau.HardScale
end

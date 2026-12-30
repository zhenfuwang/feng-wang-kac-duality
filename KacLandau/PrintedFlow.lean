import KacLandau.PrintedPacket
import KacLandau.PrintedLowerBound
import KacLandau.HardScale

/-! # Classical solutions for the actual mass of the printed product -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Barrier Parabolic.Interior
abbrev Plane := Config 2
abbrev Path := ℝ → Plane → ℝ

structure Flow (γ ε : ℝ) (χ : ℝ → ℝ) (F : Path) : Prop where
  classical : ∀ T, ClassicalSolution γ ε χ T F
  smooth : ∀ t ≥ 0, ContDiff ℝ ∞ (F t)
  int : ∀ t, Integrable (F t)
  nn : ∀ t x, 0 ≤ F t x
  mass : ∀ t, (∫ x, F t x) = ∫ x, F 0 x
  pos : 0 < ∫ x, F 0 x
  eqn : ∀ T > (0:ℝ), ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IntegrableOn (fun s => ∫ x, F s x * regularized γ ε χ 2 φ x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (∫ x, F t x * φ x) =
      (∫ x, F 0 x * φ x) + ∫ s in Ioc 0 t, ∫ x, F s x * regularized γ ε χ 2 φ x

variable {γ ε T : ℝ} {χ : ℝ → ℝ} {F : Path} {φ : Plane → ℝ}

theorem mul_op (γ ε : ℝ) (χ : ℝ → ℝ) (d : ContDiff ℝ 2 φ) (c : ℝ) (x : Plane) :
    regularized γ ε χ 2 (fun y => c * φ y) x = c * regularized γ ε χ 2 φ x := by
  have e := d.differentiable (by decide)
  have u := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
  rw [regularized_angular _ _ _ (contDiff_const.mul d),regularized_angular _ _ _ d,
    laplacian_mul d]
  have v (l : Label 2) : angular l (fun y => c * φ y) x = c * angular l φ x := by
    rw [angular_eq _ _ _ (contDiff_const.mul d),angular_eq _ _ _ d]
    have z : fderiv ℝ (fun y => c * φ y) = fun y => c • fderiv ℝ φ y := funext fun y =>
      fderiv_const_mul (e y) c
    simp only [curvature,z,fderiv_fun_const_smul (u _),
      _root_.smul_apply,smul_eq_mul,mul_add]
  rw [mul_add,Finset.mul_sum,mul_left_comm c ε]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [v]; ring

theorem mul_solution (a : ClassicalSolution γ ε χ T F) (c : ℝ) :
    ClassicalSolution γ ε χ T (fun t x => c * F t x) := by
  obtain ⟨M,b⟩ := a.bounded
  refine ⟨continuousOn_const.mul a.cont,⟨|c| * M,fun t h x => ?_⟩,
    fun t h => contDiff_const.mul (a.smooth t h),fun t h x => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b _ h _) (abs_nonneg _)
  rw [mul_op _ _ _ (a.smooth t h)]
  exact (a.equation t h x).const_mul c

theorem exists_flow {U : Plane → ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < ε) (c : ViscousWalk.Profile χ) (d : ContDiff ℝ ∞ χ) (z : ∀ r ≤ 1, χ r = 0)
    (a : ContDiff ℝ ∞ U) (n : ∀ x, 0 ≤ U x) (i : Integrable U)
    (m : 0 < ∫ x, U x) {B : ℝ} (u : 0 < B) (b : ∀ x, U x ≤ B) :
    ∃ F, Flow γ ε χ F ∧ F 0 = U ∧ ∀ t x, F t x ≤ B := by
  let Z := ∫ x, U x
  let P : PDF Plane :=
    ⟨fun x => Z⁻¹ * U x,measurable_const.mul a.continuous.measurable,
      fun x => mul_nonneg (inv_nonneg.mpr m.le) (n x),i.const_mul _,
      by rw [integral_const_mul]; exact inv_mul_cancel₀ m.ne'⟩
  have h : ContDiff ℝ ∞ P.val := contDiff_const.mul a
  obtain ⟨G,g,j,k,w,_⟩ := classical_bounded lo hi p c (smooth_rate γ p d z) h
    (mul_pos (inv_pos.mpr m) u) (fun x => mul_le_mul_of_nonneg_left (b x) (inv_nonneg.mpr m.le))
  let H (t : ℝ) (x : Plane) := Z * G t x
  have e : H 0 = U := by
    funext x
    dsimp only [H]
    rw [j]
    exact mul_inv_cancel_left₀ m.ne' _
  refine ⟨H,⟨fun T => mul_solution (g.classical T) Z,fun t ht =>
    contDiff_const.mul (g.smooth t ht),fun t => (G t).int.const_mul _,
    fun t x => mul_nonneg m.le ((G t).nonneg x),?_,by rw [e]; exact m,?_⟩,e,?_⟩
  · intro t
    simp only [H,integral_const_mul,PDF.mass]
  · intro T hp φ hφ kφ
    obtain ⟨l,r⟩ := (w T hp).equation φ hφ kφ
    have v (t) (f : Plane → ℝ) : (∫ x, H t x * f x) = Z * ∫ x, f x ∂(G t).prob := by
      simp only [H,mul_assoc,integral_const_mul,PDF.expect]
    simp_rw [v]
    refine ⟨l.const_mul Z,fun t ht => ?_⟩
    rw [r t ht,j,mul_add,integral_const_mul]
  intro t x
  exact (mul_le_mul_of_nonneg_left (k t x) m.le).trans_eq (mul_inv_cancel_left₀ m.ne' _)

theorem prod_integral {R : Velocity → ℝ} (i : Integrable R) :
    Integrable (prod R) ∧ (∫ x, prod R x) = (∫ x, R x)^2 := by
  have e : prod R = fun x => ∏ j : Fin 2, R (x j) := by funext x; simp [prod,Fin.prod_univ_two]
  rw [e,volume_pi]
  exact ⟨Integrable.fintype_prod (fun _ => i),integral_fintype_prod_eq_pow R⟩

theorem prod_smooth {R : Velocity → ℝ} (d : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (prod R) :=
  (d.comp (contDiff_apply ℝ _ (0 : Fin 2))).mul (d.comp (contDiff_apply ℝ _ (1 : Fin 2)))

end KacLandau.Appendix.Printed
end

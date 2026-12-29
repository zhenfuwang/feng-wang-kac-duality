import KacLandau.Quadratic

/-! # Nonnegative quantities in the weighted Fisher inequality -/

noncomputable section
open Finset MeasureTheory
namespace KacLandau

def momentDensity (γ : ℝ) (P : PDF Velocity) (v : Velocity) := P v * br (momentOrder γ) v

theorem momentDensity_nn (γ P v) : 0 ≤ momentDensity γ P v :=
  mul_nonneg (P.nonneg _) (br_pos _ _).le

namespace Window

variable {γ : ℝ} (w : Window γ) (b : Offset) (P : PDF Velocity) (v : Velocity)

def I (v : Velocity) := w.W v * b.e P v
def J (v : Velocity) := w.U v * b.g P v * matSq (b.H P v)
def K (v : Velocity) := w.U v * b.e P v * b.S P v
def L (v : Velocity) := w.Z v * b.e P v
def total (v : Velocity) := w.J b P v + w.K b P v + w.L b P v

theorem I_nn : 0 ≤ w.I b P v := mul_nonneg (w.W_pos _).le (b.e_nn _ _)
theorem J_nn : 0 ≤ w.J b P v := mul_nonneg (mul_pos (w.U_pos _) (b.g_pos _ _)).le (matSq_nn _)
theorem K_nn : 0 ≤ w.K b P v := mul_nonneg (mul_nonneg (w.U_pos _).le (b.e_nn _ _)) (b.S_nn _ _)
theorem L_nn : 0 ≤ w.L b P v := mul_nonneg (w.Z_pos _).le (b.e_nn _ _)
theorem total_nn : 0 ≤ w.total b P v :=
  add_nonneg (add_nonneg (w.J_nn _ _ _) (w.K_nn _ _ _)) (w.L_nn _ _ _)
theorem I_le_L : w.I b P v ≤ w.L b P v := mul_le_mul_of_nonneg_right (w.W_le_Z _) (b.e_nn _ _)

theorem K_eq : w.K b P v = w.U v * b.g P v * b.S P v ^ 2 := by rw [K,Offset.e,sq]; ring

theorem JL : w.U v * b.g P v * (matSq (b.H P v) + b.S P v) ≤ w.J b P v + w.L b P v := by
  rw [J,L,Offset.e,mul_add,mul_assoc (w.U v) _ (b.S P v)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (w.U_le_Z _) (b.e_nn _ _))

theorem JK : w.U v * b.g P v * (matSq (b.H P v) + b.S P v ^ 2) = w.J b P v + w.K b P v := by
  rw [J,w.K_eq,mul_add]

variable {P}

theorem I_int (a : Profile P.val) : Integrable (w.I b P) :=
  (w.W_test.g.mul_rapid (b.e_rap a)).integrable

theorem J_int (a : Profile P.val) : Integrable (w.J b P) :=
  ((w.U_test.g.mul (b.g_growth a)).mul_rapid (b.H_sq_rap a)).integrable

theorem K_int (a : Profile P.val) : Integrable (w.K b P) :=
  ((w.U_test.g.mul_rapid (b.e_rap a)).mul (b.S_rap a)).integrable

theorem L_int (a : Profile P.val) : Integrable (w.L b P) :=
  (w.Z_test.g.mul_rapid (b.e_rap a)).integrable

theorem total_int (a : Profile P.val) : Integrable (w.total b P) :=
  ((w.J_int b a).add (w.K_int b a)).add (w.L_int b a)

theorem loss_le {M L : ℝ} (s : Slice γ M L P) (d : Spatial γ P.val) (e : NormalEnergy P) :
    coercivity γ M * w.J b P v ≤ w.W v * b.g P v * b.loss γ P v := by
  have g := sum_le_sum (s := univ) <| fun i _ => elliptic v d e s.one s.cap (b.H P v i)
  rw [← mul_sum] at g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (mul_pos (w.W_pos v) (b.g_pos P v)).le)
  rw [J,w.U_eq,matSq]
  exact le_of_eq (by ring)

end Window
end KacLandau
end

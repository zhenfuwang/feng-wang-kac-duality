import KacLandau.Window

/-! # Weights in the Fisher estimate, its dissipation and the error terms -/

noncomputable section
open Filter Topology
namespace KacLandau.Window

variable {γ : ℝ} (w : Window γ) (x : Velocity) (i j : Axis)

def W := w.Y (theta γ)
def U := w.Y (2 * driftOrder γ)
def Z := w.Y (theta γ + driftOrder γ)

theorem W_pos : 0 < w.W x := w.Y_pos _ _
theorem U_pos : 0 < w.U x := w.Y_pos _ _
theorem Z_pos : 0 < w.Z x := w.Y_pos _ _

theorem W_test : WeightTest w.W := w.valid _
theorem U_test : WeightTest w.U := w.valid _
theorem Z_test : WeightTest w.Z := w.valid _

theorem U_eq : w.U x = w.W x * br γ x := by
  rw [W,U,Y,Y,← theta_plus,br_add]
  ring

theorem Z_eq : w.Z x = w.W x * br (driftOrder γ) x := by
  rw [W,Z,Y,Y,br_add]
  ring

theorem W_le : w.W x ≤ br (fisherOrder γ) x :=
  (w.Y_le _ _).trans (br_mono (theta_fisher γ) _)

theorem U_le_Z : w.U x ≤ w.Z x := by
  rw [w.U_eq,w.Z_eq]
  exact mul_le_mul_of_nonneg_left (br_mono (by linarith [driftOrder_ge γ]) _) (w.W_pos x).le

theorem W_le_Z : w.W x ≤ w.Z x := by
  rw [w.Z_eq]
  exact le_mul_of_one_le_right (w.W_pos x).le (br_ge (driftOrder_nn _) _)

theorem Z_sq : w.Z x ^ 2 ≤ w.U x * br (momentOrder γ) x := by
  rw [w.Z_eq,mul_pow,br_sq,← theta_plus,br_add,w.U_eq,
    show w.W x ^ 2 * (br (theta γ) x * br γ x) =
      w.W x * br γ x * (w.W x * br (theta γ) x) by ring,← w.U_eq]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (w.Y_le _ _) (br_pos _ _).le).trans (by
      rw [← sq,br_sq]; exact br_mono (theta_moment w.lo) x))
    (w.U_pos x).le

theorem W_sq : w.W x ^ 2 ≤ w.U x * w.δ⁻¹ := by
  have a : w.W x ≤ br γ x * w.δ⁻¹ := by
    rw [W,Y,div_le_iff₀ (w.den_pos x)]
    have k := br_mono (show theta γ ≤ γ + 8 by linarith [theta_diff w.lo]) x
    rw [br_add] at k
    refine k.trans ?_
    have s : w.δ * br 8 x ≤ w.den x := le_add_of_nonneg_left zero_le_one
    have b := mul_le_mul_of_nonneg_left s
      (mul_pos (br_pos γ x) (inv_pos.mpr w.pos)).le
    have t := w.pos.ne'
    calc
      _ = br γ x * w.δ⁻¹ * (w.δ * br 8 x) := by field_simp
      _ ≤ _ := b
  rw [sq,w.U_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (w.W_pos x).le

theorem W_cap : w.W x ≤ w.δ⁻¹ := by
  rw [W,Y,div_le_iff₀ (w.den_pos x),← div_eq_inv_mul,le_div_iff₀ w.pos,mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (br_mono (show theta γ ≤ 8 by linarith [theta_upper w.lo w.hi]) x) w.pos.le).trans
    (le_add_of_nonneg_left zero_le_one)

theorem dW : |dx i w.W x| ≤ 8 * w.W x :=
  w.dx_Y_le i x (theta_nn _) (by linarith [theta_upper w.lo w.hi])

theorem ddW : |second w.W x i j| ≤ 152 * w.W x :=
  w.dx_dx_Y_le i j x (theta_nn _) (by linarith [theta_upper w.lo w.hi])

theorem dU : |dx i w.U x| ≤ 8 * w.U x :=
  w.dx_Y_le i x (by linarith [driftOrder_nn γ]) (by linarith [driftOrder_upper w.hi])

theorem dZ : |dx i w.Z x| ≤ 8 * w.Z x :=
  w.dx_Y_le i x (add_nonneg (theta_nn _) (driftOrder_nn _))
    (by linarith [theta_upper w.lo w.hi,driftOrder_upper w.hi])

theorem W_drift_sq : (w.W x * br (γ+1) x)^2 ≤ w.U x * w.Z x := by
  rw [w.U_eq,w.Z_eq,mul_pow,br_sq,mul_mul_mul_comm (w.W x) _ (w.W x),← sq,br_mul]
  exact mul_le_mul_of_nonneg_left (br_mono (by linarith [driftOrder_ge γ]) _) (sq_nonneg _)

theorem Y_tendsto {s : ℕ → Window γ} (h : Tendsto (fun n => (s n).δ) atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun n => (s n).Y p x) atTop (𝓝 (br p x)) := by
  have d : Tendsto (fun n => (s n).den x) atTop (𝓝 1) := by
    simpa [den] using (tendsto_const_nhds (x := (1:ℝ))).add (h.mul_const (br 8 x))
  simpa [Y,Pi.div_def] using (tendsto_const_nhds (x := br p x)).div d one_ne_zero

end KacLandau.Window
end

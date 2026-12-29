import KacLandau.RadialPower

/-! # The divergence identities before removing the regularization -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

def delta (i j : Axis) : ℝ := if i = j then 1 else 0

theorem delta_le (i j) : |delta i j| ≤ 1 := by unfold delta; split <;> simp

@[simp] theorem delta_self (i) : delta i i = 1 := by simp [delta]

theorem dx_coord (k i : Axis) (z : Velocity) : dx k (fun x => x i) z = delta i k :=
  dx_axis _ _ _

theorem transverse_eq (z : Velocity) (i j) :
    transverse z i j = delta i j * kinetic z - z i * z j := by
  unfold delta transverse
  split <;> simp

theorem transverse_null (z : Velocity) (i : Axis) : ∑ j, z j * transverse z i j = 0 := by
  have e (j : Axis) : z j * (z i * z j) = z i * (z j)^2 := by ring
  simp only [transverse_eq,delta,mul_sub,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,e,
    sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum]
  simp [kinetic,EuclideanSpace.real_norm_sq_eq]

@[fun_prop] theorem transverse_diff (i j : Axis) :
    Differentiable ℝ (fun z => transverse z i j) := by
  simp only [transverse_eq]
  exact ((differentiable_const _).mul kinetic_diff).sub ((axis_diff _).mul (axis_diff _))

theorem dx_transverse (k i j : Axis) (z : Velocity) :
    dx k (fun v => transverse v i j) z =
      2 * z k * delta i j - (z i * delta j k + z j * delta i k) := by
  simp only [transverse_eq]
  have d : Differentiable ℝ (fun x => delta i j * kinetic x) := by fun_prop
  have a : Differentiable ℝ (fun x : Velocity => x i * x j) := (axis_diff _).mul (axis_diff _)
  rw [dx_sub _ _ d a,dx_const_mul _ _ _ kinetic_diff,dx_mul _ _ (axis_diff i) (axis_diff j),
    dx_coord,dx_coord,dx_kinetic]
  ring

theorem div_transverse (i : Axis) (z : Velocity) :
    ∑ j, dx j (fun v => transverse v i j) z = -2 * z i := by
  simp only [dx_transverse,mul_one,delta,mul_ite,mul_zero,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,Axis,
    Fintype.card_fin]
  push_cast
  ring

theorem dx_transverse_le (k i j : Axis) (z : Velocity) :
    |dx k (fun v => transverse v i j) z| ≤ 4 * ‖z‖ := by
  rw [dx_transverse]
  refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have p := axis_bound z i
  have q := axis_bound z j
  have r := axis_bound z k
  have a := delta_le i j
  have b := delta_le j k
  have c := delta_le i k
  calc
    _ ≤ 2 * ‖z‖ * 1 + (‖z‖ * 1 + ‖z‖ * 1) := by gcongr
    _ = _ := by ring

def regA (γ ε : ℝ) (i j : Axis) (z : Velocity) := pot γ ε z * transverse z i j

def regB (γ ε : ℝ) (i : Axis) (z : Velocity) := -2 * (pot γ ε z * z i)

def charge (γ ε : ℝ) (z : Velocity) :=
  2 * pot γ ε z * (3 + γ * (kinetic z / (kinetic z + ε)))

variable {γ ε : ℝ} (i j k : Axis) (z : Velocity)

@[simp] theorem regA_zero (γ : ℝ) : regA γ 0 i j z = diffusion γ z i j := by
  rw [regA,pot_zero]; rfl

@[simp] theorem regB_zero (γ : ℝ) : regB γ 0 i z = drift γ z i := by
  rw [regB,pot_zero,← mul_assoc]; rfl

@[fun_prop] theorem regA_diff (γ : ℝ) (e : 0 < ε) : Differentiable ℝ (regA γ ε i j) :=
  (pot_diff γ e).mul (transverse_diff i j)

@[fun_prop] theorem regB_diff (γ : ℝ) (e : 0 < ε) : Differentiable ℝ (regB γ ε i) :=
  (differentiable_const _).mul ((pot_diff γ e).mul (axis_diff i))

theorem dx_regA (γ : ℝ) (e : 0 < ε) :
    dx k (regA γ ε i j) z =
      pot γ ε z * dx k (fun v => transverse v i j) z +
        transverse z i j * (γ * pot γ ε z / (kinetic z + ε) * z k) := by
  unfold regA
  rw [dx_mul _ _ (pot_diff _ e) (transverse_diff i j),dx_pot _ e]

theorem dx_regB (γ : ℝ) (e : 0 < ε) :
    dx k (regB γ ε i) z =
      -2 * (pot γ ε z * delta i k + z i * (γ * pot γ ε z / (kinetic z + ε) * z k)) := by
  unfold regB
  rw [dx_const_mul _ _ _ (show Differentiable ℝ (fun x : Velocity => pot γ ε x * x i) from
    (pot_diff γ e).mul (axis_diff i)),dx_mul _ _ (pot_diff _ e) (axis_diff i),
    dx_coord,dx_pot _ e]

theorem div_regA (γ : ℝ) (e : 0 < ε) :
    ∑ j, dx j (regA γ ε i j) z = regB γ ε i z := by
  have h (j : Axis) (w : ℝ) : transverse z i j * (w * z j) = w * (z j * transverse z i j) := by ring
  simp only [dx_regA _ _ _ _ γ e,h,sum_add_distrib,← mul_sum,div_transverse,transverse_null,
    mul_zero,add_zero,regB]
  ring

theorem div_regB (γ : ℝ) (e : 0 < ε) :
    ∑ i, dx i (regB γ ε i) z = -charge γ ε z := by
  have h (i : Axis) (w : ℝ) : z i * (w * z i) = w * (z i)^2 := by ring
  simp only [dx_regB _ _ _ γ e,h,delta_self,mul_one,← mul_sum,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,charge,kinetic,EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

theorem kinetic_ratio (e : 0 < ε) : kinetic z / (kinetic z + ε) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (kinetic_nn z) (rad_pos e z).le,
    (div_le_one (rad_pos e z)).mpr (le_add_of_nonneg_right e.le)⟩

theorem charge_bounds (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) :
    0 ≤ charge γ ε z ∧ charge γ ε z ≤ 8 * pot γ ε z := by
  have p := pot_pos γ e z
  obtain ⟨a,b⟩ := kinetic_ratio z e
  unfold charge
  refine ⟨mul_nonneg (by positivity) (by nlinarith),?_⟩
  rw [show 8 * pot γ ε z = 2 * pot γ ε z * 4 by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem regA_le (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 ≤ ε) (a : ε ≤ 1) :
    |regA γ ε i j z| ≤ 2 * rough z := by
  rw [regA,abs_mul,abs_of_nonneg (pot_nn γ e z)]
  refine (mul_le_mul_of_nonneg_left (transverse_le _ _ _) (pot_nn γ e z)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pot_le l r e a (by decide) le_rfl z) (by norm_num)

theorem regB_le (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 ≤ ε) (a : ε ≤ 1) :
    |regB γ ε i z| ≤ 2 * rough z := by
  have h := pot_le l r e a (k := 1) le_rfl (by decide) z
  rw [pow_one] at h
  rw [regB,abs_mul,abs_mul,abs_neg,abs_of_nonneg (pot_nn γ e z),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (axis_bound _ _)
    (pot_nn γ e z)).trans h) (by norm_num)

theorem dx_regA_le (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) :
    |dx k (regA γ ε i j) z| ≤ 10 * (pot γ ε z * ‖z‖) := by
  have d := rad_pos e z
  have p := pot_pos γ e z
  have h : |γ| ≤ 3 := abs_le.mpr ⟨l,by linarith⟩
  rw [dx_regA _ _ _ _ _ e]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_div,abs_of_pos p,abs_of_pos d]
  calc
    _ ≤ pot γ ε z * (4 * ‖z‖) + 2 * ‖z‖^2 * (3 * pot γ ε z / (kinetic z + ε) * ‖z‖) := by
      gcongr
      · exact dx_transverse_le _ _ _ _
      · exact transverse_le _ _ _
      · exact axis_bound _ _
    _ = 4 * (pot γ ε z * ‖z‖) + 6 * (pot γ ε z * ‖z‖) * (kinetic z / (kinetic z + ε)) := by
      unfold kinetic; ring
    _ ≤ 4 * (pot γ ε z * ‖z‖) + 6 * (pot γ ε z * ‖z‖) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (kinetic_ratio z e).2 (by positivity))
    _ = _ := by ring

theorem dx_regB_le (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) :
    |dx k (regB γ ε i) z| ≤ 8 * pot γ ε z := by
  have d := rad_pos e z
  have p := pot_pos γ e z
  have h : |γ| ≤ 3 := abs_le.mpr ⟨l,by linarith⟩
  rw [dx_regB _ _ _ _ e,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [abs_mul,abs_div,abs_of_pos p,abs_of_pos d]
  calc
    _ ≤ 2 * (pot γ ε z * 1 + ‖z‖ * (3 * pot γ ε z / (kinetic z + ε) * ‖z‖)) := by
      gcongr
      · exact delta_le _ _
      · exact axis_bound _ _
      · exact axis_bound _ _
    _ = 2 * pot γ ε z + 6 * pot γ ε z * (kinetic z / (kinetic z + ε)) := by
      unfold kinetic; ring
    _ ≤ 2 * pot γ ε z + 6 * pot γ ε z * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (kinetic_ratio z e).2 (by positivity))
    _ = _ := by ring

theorem pot_fixed (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1) :
    pot γ ε z ≤ (1 + ε ^ (γ/2)) * rough z := by
  have p := Real.rpow_pos_of_pos e (γ/2)
  rcases le_total γ 0 with b|b
  · refine (Real.rpow_le_rpow_of_nonpos e
      (le_add_of_nonneg_left (kinetic_nn z)) (show γ/2 ≤ 0 by linarith)).trans ?_
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_mul_of_one_le_right (by positivity) (rough_ge _))
  · have h := (pot_nonneg b e.le a z).trans ((br_mono (show γ ≤ 2 by linarith) z).trans_eq (br_two _))
    refine h.trans (le_trans ?_ (le_mul_of_one_le_left (rough_pos _).le
      (le_add_of_nonneg_right p.le)))
    exact (le_self_pow₀ (size_ge z) (by decide : (3:ℕ) ≠ 0)).trans
      (le_add_of_nonneg_right (singular_nn _))

theorem regA_mild (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 ≤ ε) (a : ε ≤ 1) :
    Mild (regA γ ε i j) := by
  refine ⟨?_,2,by norm_num,fun z => regA_le _ _ z l r e a⟩
  unfold regA pot
  exact ((kinetic_cont.measurable.add measurable_const).pow_const _).mul
    (transverse_diff _ _).continuous.measurable

theorem regB_mild (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 ≤ ε) (a : ε ≤ 1) :
    Mild (regB γ ε i) := by
  refine ⟨?_,2,by norm_num,fun z => regB_le _ z l r e a⟩
  unfold regB pot
  fun_prop

theorem dx_regA_mild (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1) :
    Mild (dx k (regA γ ε i j)) := by
  refine ⟨?_,10,by norm_num,fun z => (dx_regA_le _ _ _ z l r e).trans ?_⟩
  · have := (transverse_diff i j).continuous
    have := (pot_diff γ e).continuous
    simp only [show dx k (regA γ ε i j) = _ from funext fun z => dx_regA i j k z γ e,dx_transverse]
    fun_prop
  · have h := pot_le l r e.le a (k := 1) le_rfl (by decide) z
    rw [pow_one] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem dx_regB_mild (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1) :
    Mild (dx k (regB γ ε i)) := by
  refine ⟨?_,8 * (1 + ε ^ (γ/2)),by positivity,
    fun z => (dx_regB_le _ _ z l r e).trans ?_⟩
  · have := (pot_diff γ e).continuous
    rw [show dx k (regB γ ε i) = _ from funext fun z => dx_regB i k z γ e]
    fun_prop
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pot_fixed z r e a) (by norm_num)

theorem diffusion_mild (l : -3 ≤ γ) (r : γ ≤ 1) :
    Mild (fun z => diffusion γ z i j) := by
  simpa only [show regA γ 0 i j = _ from funext fun z => regA_zero i j z γ]
    using regA_mild i j l r le_rfl zero_le_one

theorem drift_mild (l : -3 ≤ γ) (r : γ ≤ 1) :
    Mild (fun z => drift γ z i) := by
  simpa only [show regB γ 0 i = _ from funext fun z => regB_zero i z γ]
    using regB_mild i l r le_rfl zero_le_one

theorem regA_lim (γ : ℝ) :
    Tendsto (fun ε => regA γ ε i j z) (𝓝[>] 0) (𝓝 (diffusion γ z i j)) := by
  by_cases h : z = 0
  · subst z
    simp [regA,transverse,kinetic]
  exact (pot_lim γ z h).mul_const _

theorem regB_lim (γ : ℝ) :
    Tendsto (fun ε => regB γ ε i z) (𝓝[>] 0) (𝓝 (drift γ z i)) := by
  by_cases h : z = 0
  · subst z
    simp [regB]
  rw [drift,mul_assoc]
  exact ((pot_lim γ z h).mul_const _).const_mul _

end KacLandau
end

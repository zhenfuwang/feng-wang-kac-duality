import KacLandau.Slab

/-! # Transverse diffusion away from a thin slab -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace KacLandau

variable (v w u : Velocity)

theorem lagrange_identity :
    ∑ i, ∑ j, (v i * u j - v j * u i)^2 = 2 * gram v u := by
  have e (i j) : (v i * u j - v j * u i)^2 =
      v i ^ 2 * u j ^ 2 + u i ^ 2 * v j ^ 2 - 2 * (v i * u i * (v j * u j)) := by ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,gram,← dot_vel,dot,
    kinetic,EuclideanSpace.real_norm_sq_eq]
  ring

theorem minor_le (i j : Axis) :
    (v i * u j - v j * u i)^2 ≤ 2 * gram v u := by
  rw [← lagrange_identity]
  exact (single_le_sum (f := fun k => (v i * u k - v k * u i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun a => ∑ b, (v a * u b - v b * u a)^2)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i))

theorem axis_max : ∃ i : Axis, kinetic u ≤ 3 * (u i)^2 := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun j => u j ^ 2) univ_nonempty
  refine ⟨i,?_⟩
  rw [kinetic,EuclideanSpace.real_norm_sq_eq]
  simpa [Axis] using sum_le_card_nsmul univ (fun j => u j ^ 2) (u i ^ 2) h

def lineCenter (v u : Velocity) (i j : Axis) (x : ℝ) := v j - (v i - x) * u j / u i

theorem line_meas (i j : Axis) : Measurable (lineCenter v u i j) := by
  unfold lineCenter
  fun_prop

theorem off_line {i j : Axis} {d : ℝ} (hd : 0 < d) (hu : u ≠ 0)
    (e : kinetic u ≤ 3 * u i ^ 2)
    (a : d ≤ |w j - lineCenter v u i j (w i)|) :
    d^2 * kinetic u ≤ 6 * gram (v-w) u ∧ d^2 ≤ 6 * ‖v-w‖^2 := by
  have p : 0 < kinetic u := pow_pos (norm_pos_iff.mpr hu) _
  have s : u i ≠ 0 := fun k => by rw [k] at e; linarith
  have b := pow_le_pow_left₀ hd.le a 2
  rw [sq_abs] at b
  have t : (w j - lineCenter v u i j (w i)) * u i =
      (v-w) i * u j - (v-w) j * u i := by
    simp only [lineCenter,PiLp.sub_apply]
    field_simp
    ring
  have x := mul_le_mul_of_nonneg_right b (sq_nonneg (u i))
  rw [← mul_pow _ (u i),← mul_pow _ (u i),t] at x
  have k : d^2 * kinetic u ≤ 6 * gram (v-w) u := by
    linarith only [x,minor_le (v-w) u i j,mul_le_mul_of_nonneg_left e (sq_nonneg d)]
  refine ⟨k,le_of_mul_le_mul_right ?_ p⟩
  unfold gram at k
  change d^2 * kinetic u ≤ 6 * kinetic (v-w) * kinetic u
  linarith [sq_nonneg ⟪v-w,u⟫]

def kernelFloor (γ d : ℝ) :=
  min (34 ^ (γ/2)) ((34 * (1 + 6 / d^2)) ^ (-(γ/2)))

theorem kernelFloor_pos (γ d : ℝ) : 0 < kernelFloor γ d := by
  unfold kernelFloor
  exact lt_min (by positivity) (by positivity)

theorem radius_power (γ : ℝ) (z : Velocity) :
    (‖z‖^2)^(γ/2) = ‖z‖^γ := by
  rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),show 2*(γ/2)=γ by ring]

theorem off_power (γ : ℝ) {d : ℝ} (hd : 0 < d) (a : d^2 ≤ 6 * ‖v-w‖^2)
    (b : ‖w‖ ≤ 4) :
    kernelFloor γ d * br γ v ≤ ‖v-w‖^γ := by
  have e : size w ≤ 17 := by unfold size kinetic; nlinarith [norm_nonneg w]
  have p : 0 < ‖v-w‖^2 := by nlinarith [sq_pos_of_pos hd]
  rw [← radius_power]
  rcases le_total γ 0 with h|h
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (br_pos γ v).le) ?_
    rw [br,← Real.mul_rpow (by norm_num) (size_pos _).le]
    refine Real.rpow_le_rpow_of_nonpos p ?_ (by linarith)
    have q := (size_sub v w).trans (mul_le_mul_of_nonneg_left e
      (mul_nonneg (by norm_num) (size_pos _).le))
    change kinetic (v-w) ≤ _
    linarith [show size (v-w) = 1+kinetic (v-w) from rfl]
  · let A := 34 * (1 + 6 / d^2)
    have q : 0 < A := by unfold A; positivity
    have n : size v ≤ A * ‖v-w‖^2 := by
      have c := size_add (v-w) w
      rw [sub_add_cancel] at c
      have r : 1 ≤ 6 / d^2 * ‖v-w‖^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd),one_mul]
        exact a
      refine c.trans ((mul_le_mul_of_nonneg_left e (by have := size_pos (v-w); positivity)).trans ?_)
      unfold A size kinetic
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (br_pos γ v).le) ?_
    rw [Real.rpow_neg q.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos q _),
      ← Real.mul_rpow q.le p.le]
    exact Real.rpow_le_rpow (size_pos _).le n (by linarith)

theorem off_diffusion (γ : ℝ) {i j : Axis} {d : ℝ} (hd : 0 < d) (hu : u ≠ 0)
    (e : kinetic u ≤ 3 * u i ^ 2) (h : ‖w‖ ≤ 4) (s : w ∉ slab i j (lineCenter v u i j) d) :
    kernelFloor γ d * d^2 / 6 * br γ v * kinetic u ≤
      form (diffusion γ (v-w)) u.ofLp u.ofLp := by
  have a : d ≤ |w j - lineCenter v u i j (w i)| :=
    le_of_not_ge fun b => s ⟨h,b⟩
  obtain ⟨b,c⟩ := off_line v w u hd hu e a
  rw [diffusion_form]
  have r := mul_le_mul (off_power v w γ hd c h) b (mul_nonneg (sq_nonneg d) (kinetic_nn u))
    (Real.rpow_nonneg (norm_nonneg _) _)
  linarith only [r]

end KacLandau
end

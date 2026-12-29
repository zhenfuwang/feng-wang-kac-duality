import KacLandau.Moment

/-! # Pointwise majorants for convolution with powers from -2 to 6 -/

noncomputable section
open MeasureTheory Filter Set
namespace KacLandau

def zoom (v z : Velocity) := size v ^ 3 * singular (size v • z)

theorem zoom_nn (v z) : 0 ≤ zoom v z :=
  mul_nonneg (pow_nonneg (size_pos _).le _) (singular_nn _)

theorem zoom_int (v) : Integrable (zoom v) :=
  (singular_int.comp_smul (size_pos v).ne').const_mul _

theorem zoom_mass (v) : ∫ z, zoom v z = ∫ z, singular z := by
  unfold zoom
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume singular _
    (hR := (size_pos _).le),dim_three,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (size_pos v).ne'),one_mul]

theorem zoom_near (v z) (h : size v * ‖z‖ < 1) :
    zoom v z = size v * ‖z‖ ^ (-2:ℝ) := by
  have e : ‖size v • z‖ = size v * ‖z‖ := by rw [norm_smul,Real.norm_of_nonneg (size_pos _).le]
  rw [zoom,singular_value (e.trans_lt h),e,Real.mul_rpow (size_pos _).le (norm_nonneg _),
    Real.rpow_neg (size_pos _).le,Real.rpow_two]
  have := size_pos v
  field_simp

theorem br_six (v) : br 6 v = size v ^ 3 := by
  rw [br,show (6:ℝ)/2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem br_norm_le {p : ℝ} (h : 0 ≤ p) (z : Velocity) : ‖z‖^p ≤ br p z := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_le_br z) h).trans_eq ?_
  rw [br,← Real.rpow_mul (size_pos _).le,br,show (1:ℝ)/2*p=p/2 by ring]

theorem br_norm_far {p : ℝ} (h : 0 ≤ p) {z : Velocity} (u : 1 ≤ ‖z‖) :
    br p z ≤ 2 ^ (p/2) * ‖z‖ ^ p := by
  have b : size z ≤ 2 * ‖z‖^2 := by unfold size kinetic; nlinarith
  refine (Real.rpow_le_rpow (size_pos _).le b (show 0 ≤ p/2 by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),
    show 2*(p/2)=p by ring]

theorem br_plus_le {p : ℝ} (h : 0 ≤ p) (v w) : br p (v+w) ≤ 2 ^ (p/2) * br p v * br p w := by
  simpa only [sub_neg_eq_add,br,size,kinetic,norm_neg] using br_sub_le h v (-w)

theorem br_shift {p : ℝ} (h : 0 ≤ p) (v w : Velocity) :
    br p v ≤ 2 ^ (p/2) * br p (v-w) * br p w := by
  simpa only [sub_add_cancel] using br_plus_le h (v-w) w

theorem br_sub_six {p : ℝ} (h : 0 ≤ p) (r : p ≤ 6) (v w : Velocity) :
    br p (v-w) ≤ 8 * br p v * br 6 w := by
  have k : (2:ℝ)^(p/2) ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show p/2 ≤ 3 by linarith)).trans_eq ?_
    norm_num
  refine (br_sub_le h v w).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right k (br_pos _ _).le) (br_mono r w)
    (br_pos _ _).le (mul_nonneg (by norm_num) (br_pos _ _).le)

theorem negative_far {p : ℝ} (h : 0 ≤ p) (r : p ≤ 2) (v w : Velocity)
    (a : 1 ≤ ‖v-w‖) :
    br p v * ‖v-w‖ ^ (-p) ≤ 4 * br 6 w := by
  have b : (2:ℝ)^(p/2) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show p/2 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have n := zero_lt_one.trans_le a
  rw [Real.rpow_neg (norm_nonneg _),mul_inv_le_iff₀ (Real.rpow_pos_of_pos n _)]
  refine (br_shift h v w).trans ?_
  have d := br_norm_far h a
  have f := br_mono (show p ≤ 6 by linarith) w
  have u := br_pos p (v-w)
  have t := br_pos 6 w
  have s := br_pos p w
  calc
    _ ≤ 2 * (2 * ‖v-w‖^p) * br 6 w := by
      have y := d.trans (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg (norm_nonneg _) _))
      gcongr
    _ = _ := by ring

theorem negative_near {p : ℝ} (l : -2 ≤ p) (h : p < 0) (v w : Velocity)
    (a : ‖v-w‖ < 1) :
    br (-p) v * ‖v-w‖^p ≤ 64 * br 6 w + zoom v (v-w) := by
  have n := size_pos v
  have pw := br_pos 6 w
  have z := zoom_nn v (v-w)
  have b : ‖v-w‖^p ≤ ‖v-w‖ ^ (-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) a.le l
      (fun _ e => (h.ne e).elim)
  have d := (br_mono (show -p ≤ 2 by linarith) v).trans_eq (br_two _)
  refine (mul_le_mul d b (by positivity) n.le).trans ?_
  rcases lt_or_ge (size v * ‖v-w‖) 1 with t|t
  · rw [zoom_near _ _ t]
    exact le_add_of_nonneg_left (by positivity)
  have k : size v ≤ 4 * size w := by
    have u : size (v-w) ≤ 2 := by unfold size kinetic; nlinarith [norm_nonneg (v-w)]
    have m := size_add (v-w) w
    rw [sub_add_cancel] at m
    nlinarith [mul_le_mul_of_nonneg_right u (size_pos w).le]
  have y : ‖v-w‖ ^ (-2:ℝ) ≤ size v ^ 2 := by
    have p' : 0 < ‖v-w‖ := pos_of_mul_pos_right (zero_lt_one.trans_le t) n.le
    rw [Real.rpow_neg p'.le,Real.rpow_two,inv_le_iff_one_le_mul₀ (pow_pos p' 2),← mul_pow]
    exact one_le_pow₀ t
  calc
    _ ≤ size v * size v ^ 2 := mul_le_mul_of_nonneg_left y n.le
    _ = size v ^ 3 := by ring
    _ ≤ (4 * size w) ^ 3 := pow_le_pow_left₀ n.le k _
    _ = 64 * br 6 w := by rw [br_six]; ring
    _ ≤ _ := le_add_of_nonneg_right z

theorem power_zoom {p : ℝ} (l : -2 ≤ p) (r : p ≤ 6) (v w : Velocity) :
    ‖v-w‖^p ≤ br p v * (64 * br 6 w + zoom v (v-w)) := by
  have n := zoom_nn v (v-w)
  have a := br_pos 6 w
  have b := br_pos p v
  rcases le_or_gt 0 p with h|h
  · refine (br_norm_le h _).trans ((br_sub_six h r v w).trans ?_)
    rw [mul_comm 8,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) b.le
  have k : br (-p) v * ‖v-w‖^p ≤ 64 * br 6 w + zoom v (v-w) := by
    rcases lt_or_ge ‖v-w‖ 1 with q|q
    · exact negative_near l h _ _ q
    have u := negative_far (show 0 ≤ -p by linarith) (by linarith) v w q
    rw [neg_neg] at u
    linarith only [u,n,a]
  rwa [br_neg,inv_mul_le_iff₀ b] at k

theorem PDF.integrable_of_cap {P : PDF Velocity} {M : ℝ} (b : ∀ᵐ v, P v ≤ M)
    {g : Velocity → ℝ} (i : Integrable g) : Integrable g P.prob :=
  P.expect_int.mpr (i.bdd_mul P.meas.aestronglyMeasurable
    (b.mono fun x h => (Real.norm_of_nonneg (P.nonneg x)).le.trans h))

def powerConst (M L : ℝ) := 64 * L + M * ∫ z, singular z

theorem powerConst_ge {M L : ℝ} (m : 1 ≤ M) (l : 1 ≤ L) : 1 ≤ powerConst M L := by
  have k := mul_nonneg (zero_le_one.trans m) (integral_nonneg (μ := volume) singular_nn)
  unfold powerConst
  linarith

structure Slice (γ M L : ℝ) (P : PDF Velocity) : Prop where
  lo : -3 ≤ γ
  hi : γ ≤ 1
  one : 1 ≤ M
  large : 1 ≤ L
  cap : ∀ᵐ x, P x ≤ M
  int : Integrable (br (momentOrder γ)) P.prob
  bound : (∫ v, br (momentOrder γ) v ∂P.prob) ≤ L

namespace Slice

variable {P : PDF Velocity} {γ M L p : ℝ} (h : Slice γ M L P)
include h

theorem lower_int (r : p ≤ momentOrder γ) : Integrable (br p) P.prob := br_int_mono h.int r

theorem lower_le (r : p ≤ momentOrder γ) : (∫ v, br p v ∂P.prob) ≤ L :=
  (integral_mono (h.lower_int r) h.int (br_mono r)).trans h.bound

theorem power (l : -2 ≤ p) (r : p ≤ 6) (v : Velocity) :
    Integrable (fun w => ‖v-w‖ ^ p) P.prob ∧
      (∫ w, ‖v-w‖ ^ p ∂P.prob) ≤ powerConst M L * br p v := by
  have j : Integrable (fun w => zoom v (v-w)) P.prob :=
    PDF.integrable_of_cap h.cap ((zoom_int v).comp_sub_left v)
  have i := (h.lower_int (momentOrder_ge γ)).const_mul 64
  have k : Integrable (fun w => br p v * (64 * br 6 w + zoom v (v-w))) P.prob :=
    (i.add j).const_mul _
  have t : Integrable (fun w => ‖v-w‖ ^ p) P.prob := by
    refine k.mono' (show Measurable (fun w => ‖v-w‖ ^ p) by fun_prop).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact power_zoom l r v w
  refine ⟨t,(integral_mono t k (power_zoom l r v)).trans ?_⟩
  rw [integral_const_mul,integral_add i j,integral_const_mul,mul_comm (powerConst M L)]
  have u := PDF.local_le h.cap (zoom_int v) (zoom_nn v) v
  rw [zoom_mass] at u
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h.lower_le (momentOrder_ge _)) (by norm_num)) u) (br_pos _ _).le

theorem strength_le {k : ℕ} (s : 1 ≤ k) (t : k ≤ 2) (v : Velocity) :
    convolve (strength γ k) P.val v ≤ powerConst M L * br (γ + k) v := by
  have u : (1:ℝ) ≤ k := by exact_mod_cast s
  have w : (k:ℝ) ≤ 2 := by exact_mod_cast t
  obtain ⟨i,b⟩ := h.power (p := γ+k) (by linarith [h.lo]) (by linarith [h.hi]) v
  rw [← Mild.inner]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => ?_) i
    (ae_of_all _ fun x => ?_)) b
  · unfold strength; positivity
  by_cases a : ‖v-x‖ = 0
  · simp only [strength,a,zero_pow (show k ≠ 0 by omega),mul_zero]
    exact Real.rpow_nonneg le_rfl _
  exact (Real.rpow_add_natCast a γ k).symm.le

theorem a_bound (d : Rapid P.val) (v : Velocity) (i j : Axis) :
    |aBar γ P.val v i j| ≤ (2 * powerConst M L) * br (γ+2) v := by
  have e := h.strength_le (k := 2) (by decide) le_rfl v
  push_cast at e
  rw [mul_assoc]
  exact (abs_convolve_le v (strength_mild h.lo h.hi (k := 2) (by decide) le_rfl)
    (fun z => diffusion_le γ z i j) d P.nonneg).trans (mul_le_mul_of_nonneg_left e (by norm_num))

theorem b_bound (d : Rapid P.val) (v : Velocity) (i : Axis) :
    |bBar γ P.val v i| ≤ (2 * powerConst M L) * br (γ+1) v := by
  have e := h.strength_le (k := 1) le_rfl (by decide) v
  push_cast at e
  rw [mul_assoc]
  refine (abs_convolve_le v (strength_mild h.lo h.hi (k := 1) le_rfl (by decide))
    (K := fun z => drift γ z i) (fun z => ?_) d P.nonneg).trans
    (mul_le_mul_of_nonneg_left e (by norm_num))
  simpa only [strength,pow_one] using drift_le γ z i

theorem da_bound (d : Profile P.val) (v : Velocity) (k i j : Axis) :
    |dA γ P.val v k i j| ≤ (10 * powerConst M L) * br (γ+1) v := by
  have e := h.strength_le (k := 1) le_rfl (by decide) v
  push_cast at e
  rw [mul_assoc]
  exact (partial_diffusion_le v i j k h.lo h.hi d P.nonneg).trans
    (mul_le_mul_of_nonneg_left e (by norm_num))

end Slice

end KacLandau
end

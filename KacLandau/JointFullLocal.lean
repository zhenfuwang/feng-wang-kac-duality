import KacLandau.JointFullDiagonal

/-! # Local integrability of weighted gradient products, including Coulomb -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def term (γ : ℝ) (i j k : Fin n) (c : Axis) (g : Config n → ℝ) (x : Config n) :=
  grad g x k c + (γ * dz i j k * z i j x c / ‖z i j x‖ ^ 2) * g x

theorem grad_power (γ : ℝ) (i j k : Fin n) (c : Axis) (d : ContDiff ℝ 1 g)
    {x : Config n} (e : z i j x ≠ 0) :
    grad (fun y => power i j γ y * g y) x k c = power i j γ x * term γ i j k c g x := by
  have h := power_derivative i j γ e k c
  unfold grad dir
  unfold dir at h
  rw [fderiv_fun_mul (power_diff i j γ e) (d.differentiable one_ne_zero x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,h,term,grad,dir]
  ring

theorem term_bound (γ : ℝ) (i j k : Fin n) (a b c : Axis)
    (d : ContDiff ℝ 2 g) (s : Set (Config n)) (l : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, z i j x ≠ 0 → |term γ i j k c (X i j a b g) x| ≤ C := by
  have t : Continuous (fun x => grad (X i j a b g) x k c) :=
    ((X_diff i j a b d).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C,h⟩ := l.exists_bound_of_continuousOn t.continuousOn
  obtain ⟨D,u⟩ := l.exists_bound_of_continuousOn (d.continuous_fderiv (by decide)).continuousOn
  refine ⟨|C| + |γ * dz i j k| * |D|,by positivity,fun x hx e => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add
    ((Real.norm_eq_abs _).symm.le.trans ((h x hx).trans (le_abs_self _))) ?_)
  have y : |X i j a b g x| ≤ |D| * ‖z i j x‖ :=
    (Real.norm_eq_abs _).symm.le.trans (((fderiv ℝ g x).le_opNorm (firstV (i,j,a,b) x)).trans
      (mul_le_mul ((u x hx).trans (le_abs_self _)) (firstV_norm _ _) (norm_nonneg _)
        (abs_nonneg _)))
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖z i j x‖)]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (axis_bound _ _) (abs_nonneg _)) (sq_nonneg _)) y
    (abs_nonneg _) (by positivity)).trans_eq ?_
  have b' := norm_ne_zero_iff.mpr e
  field_simp

theorem local_integrable {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1) (r : i ≠ j)
    (a b : Axis) (k : Fin n) (c : Axis)
    (d : ContDiff ℝ 3 g) (e : EvenPair i j g)
    (l : HasCompactSupport w) (m : ContDiff ℝ 1 w) :
    Integrable (fun x => w x * (grad (X i j a b g) x k c *
      grad (fun y => power i j γ y * X i j a b g y) x k c)) := by
  let Xg := X i j a b g
  let A (x : Config n) := w x * grad Xg x k c
  have cd : ContDiff ℝ 1 A :=
    m.mul (((tangent_two (i,j,a,b) d).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  obtain ⟨C,p,h⟩ := diag_bound r cd l.mul_right (fun x hx =>
    mul_eq_zero_of_right _ (angular_diag r (d.of_le (by decide)) e a b _ hx))
  obtain ⟨B,q,y⟩ := term_bound γ i j k a b c (d.of_le (by decide)) _ l
  let T := term γ i j k c Xg
  have o : Continuous (z i j) := (L i j).continuous
  have u := X_diff i j a b (d.of_le (by decide))
  have v : Measurable T := by
    have s : Continuous (fun x => grad Xg x k c) :=
      (u.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have b' : Continuous (fun x => z i j x c) := (Z i j c).continuous
    have j' : Continuous Xg := u.continuous
    unfold T term; fun_prop
  have k' : Integrable (fun x => power i j γ x * (A x * T x)) := by
    refine ((envelope_int i j).const_mul (16 * (C * B))).mono'
      ((o.norm.measurable.pow_const γ).mul (cd.continuous.measurable.mul v)).aestronglyMeasurable ?_
    filter_upwards [Root.Uniqueness.separate n] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (show 0 ≤ power i j γ x from Real.rpow_nonneg (norm_nonneg _) _)]
    apply to_envelope (i,j,a,b) x lo hi (mul_nonneg p q)
    change |A x * T x| ≤ C * B / scale x ^ order n * (‖z i j x‖ + ‖z i j x‖ ^ 2)
    have sc := scale_pos x
    by_cases jx : x ∈ tsupport w
    · rw [abs_mul]
      refine (mul_le_mul (h x) (y x jx (norm_pos_iff.mp (hx (i,j,a,b) r)))
        (abs_nonneg _) (by positivity)).trans ?_
      rw [show C / scale x ^ order n * ‖z i j x‖ * B =
        C * B / scale x ^ order n * ‖z i j x‖ by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    have z' : A x = 0 := by simp [A,image_eq_zero_of_notMem_tsupport jx]
    rw [z',zero_mul,abs_zero]; positivity
  apply k'.congr
  filter_upwards [Root.Uniqueness.separate n] with x hx
  rw [grad_power γ i j k c u (norm_pos_iff.mp (hx (i,j,a,b) r))]
  unfold A T Xg
  ring

end KacLandau.JointFisher.Angular.Full
end

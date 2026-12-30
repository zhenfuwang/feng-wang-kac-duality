import KacLandau.HardStripField
import KacLandau.PrintedJumpVolume

/-! # The lower order terms of the Fisher test on a strip -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard
open JointFisher

variable {κ : ℝ → ℝ}

private theorem scale_dilation (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (a : ℝ) :
    (dilation d k a).val = fun x => a • (dilation d k 1).val x := by
  funext x
  simp only [dilation,one_mul,smul_smul]

private theorem scale_div (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (a : ℝ) (x : Config 2) :
    JointFisher.div (dilation d k a) x = a * JointFisher.div (dilation d k 1) x := by
  rw [JointFisher.div,scale_dilation,fderiv_fun_const_smul
    ((dilation d k 1).smooth.differentiable (by decide) x)]
  change LinearMap.trace ℝ (Config 2)
    (a • (fderiv ℝ (dilation d k 1).val x).toLinearMap) = _
  rw [map_smul]
  rfl

private theorem inactive {h r : ℝ} (p : 0 < h) (u : r ∉ Icc (1-2*h) (1+2*h)) :
    strip h r = 0 := by
  rcases lt_or_ge r (1-2*h) with b|b
  · have e : (r-1)/h < -2 := (div_lt_iff₀ p).mpr (by linarith)
    rw [strip,profile_zero _ (by linarith),profile_zero _ (by linarith),sub_self]
  have e : 2 < (r-1)/h := (lt_div_iff₀ p).mpr (by
    linarith [lt_of_not_ge (fun k => u ⟨b,k⟩)])
  rw [strip,profile_truncation.far _ (by linarith),profile_truncation.far _ e.le,sub_self]

theorem rem_cost (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ) {M : ℝ} (p : 0 < M) :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧
      ∀ h ∈ Ioc (0:ℝ) (1/8), ∀ a ≥ (0:ℝ),
        (∀ x, R < energy x → (localField h (dilation d k a)).val x = 0) ∧
        ∀ G : Config 2 → ℝ, Continuous G → (∀ x, G x ∈ Icc 0 M) →
          Integrable (fun x => G x * remainder h (dilation d k a) x) ∧
          |∫ x, G x * remainder h (dilation d k a) x| ≤ (a+a^2)*K*h := by
  let V := dilation d k 1
  have cd : Continuous (JointFisher.div V) := by
    let L : (Config 2 →L[ℝ] Config 2) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (Config 2)).comp (ContinuousLinearMap.coeLM ℝ)
    exact L.continuous_of_finiteDimensional.comp (V.smooth.continuous_fderiv (by decide))
  have kd : HasCompactSupport (JointFisher.div V) :=
    (V.support.fderiv ℝ).comp_left (g := fun A : Config 2 →L[ℝ] Config 2 =>
      LinearMap.trace ℝ (Config 2) A.toLinearMap) (by simp)
  have ce := energy_cont.comp V.smooth.continuous
  have ke : HasCompactSupport (energy ∘ V.val) :=
    V.support.comp_left (by simp [energy,total,kinetic])
  obtain ⟨B,v⟩ := kd.exists_bound_of_continuous cd
  obtain ⟨D,w⟩ := ke.exists_bound_of_continuous ce
  obtain ⟨r,m⟩ := (kd.isCompact.union V.support.isCompact).bddAbove_image energy_cont.continuousOn
  let R := 1+|r|
  let C := 2*|B| + |D|
  let J := 24 * volume.real (shell 2 R)
  have n : 0 ≤ J := mul_nonneg (by norm_num) measureReal_nonneg
  have z : 0 ≤ C := by unfold C; positivity
  have zz (x : Config 2) (hx : R < energy x) : JointFisher.div V x = 0 ∧ V.val x = 0 := by
    have e : x ∉ tsupport (JointFisher.div V) ∪ tsupport V.val := fun u =>
      hx.not_ge ((m (mem_image_of_mem energy u)).trans (by unfold R; linarith [le_abs_self r]))
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => e (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h => e (Or.inr h))⟩
  refine ⟨1+M*C*J,R,by positivity,by unfold R; positivity,?_⟩
  intro h hh a ha
  constructor
  · intro x hx
    change strip h (s x) • (dilation d k a).val x = 0
    simp only [scale_dilation,show (dilation d k 1).val x = 0 from (zz x hx).2,
      smul_zero]
  intro G g e
  have id (x : Config 2) :
      remainder h (dilation d k a) x =
        2 * (strip h (s x) * (a * JointFisher.div V x)) -
          strip h (s x)^2 * (a^2 * energy (V.val x)) := by
    rw [remainder,scale_div,scale_dilation,Heat.energy_smul]
  constructor
  · simp_rw [id]
    have t := (strip_smooth h).continuous.comp s_smooth.continuous
    exact (g.mul ((continuous_const.mul (t.mul (continuous_const.mul cd))).sub
      ((t.pow 2).mul (continuous_const.mul ce)))).integrable_of_hasCompactSupport
        (kd.mul_left.mul_left.mul_left.sub ke.mul_left.mul_left).mul_left
  refine (strip_integral_bound (R := R) (K := M * ((a+a^2)*C)) hh.1 hh.2 ?_ ?_).trans ?_
  · intro x
    rw [abs_mul,id,abs_of_nonneg (e _).1]
    refine mul_le_mul (e _).2 ((abs_sub _ _).trans ?_) (abs_nonneg _) p.le
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg a),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_mul]
    have b : |JointFisher.div V x| ≤ |B| := (v x).trans (le_abs_self _)
    have r' : |energy (V.val x)| ≤ |D| := (w x).trans (le_abs_self _)
    refine add_le_add ?_ ?_
    · calc
        _ ≤ 2 * (1 * (a * |B|)) := by gcongr; exact strip_bound _ _
        _ = a * (2 * |B|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) ha
    calc
      _ ≤ 1^2 * (a^2 * |D|) := by gcongr; exact strip_bound _ _
      _ = a^2 * |D| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  · intro x hx
    rw [id]
    by_cases t : s x ∈ Icc (1-2*h) (1+2*h)
    · have u := zz x (lt_of_not_ge (fun l => hx ⟨l,t⟩))
      simp [u.1,u.2,energy,total,kinetic]
    simp [inactive hh.1 t]
  change M * ((a+a^2)*C) * (J*h) ≤ _
  rw [show M * ((a+a^2)*C) * (J*h) = (a+a^2) * (M*C*J) * h by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity)) hh.1.le

end KacLandau.Appendix.Printed
end

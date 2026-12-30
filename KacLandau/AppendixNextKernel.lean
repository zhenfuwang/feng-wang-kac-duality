import KacLandau.EntropyRootCut
import KacLandau.EntropyRootCommute

/-! # Scale-independent estimates for the energy mollifier -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

def envelope (m : ℕ) (x : Config n) := ‖fderiv ℝ (kernel m) x‖ * ‖x‖

theorem envelope_cont : Continuous (envelope m (n := n)) :=
  ((kernel_smooth m).continuous_fderiv (by decide)).norm.mul continuous_norm

theorem envelope_compact : HasCompactSupport (envelope m (n := n)) :=
  (((kernel_compact m).fderiv ℝ).norm).mul_right

theorem envelope_int : Integrable (envelope m (n := n)) :=
  (envelope_cont m).integrable_of_hasCompactSupport (envelope_compact m)

theorem scale_raw (x : Config n) : raw m x = raw 0 ((radius m)⁻¹ • x) := by
  have a : energy ((radius m)⁻¹ • x) = (radius m)⁻¹ ^ 2 * energy x := by
    simp [energy,KacLandau.total,kinetic,Finset.mul_sum,norm_smul,abs_of_pos (radius_pos m),mul_pow]
  have b : radius 0 = 1 := by norm_num [radius]
  have p := (radius_pos m).ne'
  simp only [raw,ContDiffBump.toFun,Function.comp_apply,ballBump,sub_zero,b,a,smul_eq_mul]
  have z : radius m ^ 2 / (radius m ^ 2 / 2) = 1 ^ 2 / ((1:ℝ) ^ 2 / 2) := by field_simp
  rw [z]
  congr 1
  field_simp


theorem envelope_mass : (∫ x : Config n, envelope m x) = ∫ x : Config n, envelope 0 x := by
  let r := (radius m)⁻¹
  let c := |(r ^ Module.finrank ℝ (Config n))⁻¹|
  have pr : 0 < r := inv_pos.mpr (radius_pos m)
  have pc : 0 < c := abs_pos.mpr (by positivity)
  have z : (∫ x : Config n, raw m x) = c * ∫ x : Config n, raw 0 x := by
    simp_rw [scale_raw m]
    exact Measure.integral_comp_smul volume (raw 0) r
  have e : (kernel m : Config n → ℝ) = fun x => c⁻¹ • kernel 0 (r • x) := by
    funext x
    rw [kernel,kernel,z,scale_raw m,smul_eq_mul]
    dsimp [r]
    ring
  have a (x : Config n) : envelope m x = c⁻¹ • envelope 0 (r • x) := by
    have d := (((kernel_smooth 0).differentiable one_ne_zero (r • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul c⁻¹
    have j : fderiv ℝ (kernel m) x =
        (c⁻¹ * r) • fderiv ℝ (kernel 0) (r • x) := by
      rw [e]
      refine d.fderiv.trans ?_
      ext v
      simp [mul_smul]
    simp only [envelope,j,norm_smul,smul_eq_mul,norm_eq_abs,abs_of_pos pr,
      abs_of_pos (mul_pos (inv_pos.mpr pc) pr)]
    ring
  simp_rw [a]
  rw [integral_smul,Measure.integral_comp_smul,← mul_smul,inv_mul_cancel₀ pc.ne',one_smul]


local instance : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
    (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
    (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩

theorem conv_le {M : ℝ} (i : Integrable f) (b : ∀ᵐ y, |f y| ≤ M)
    (c : Continuous g) (k : HasCompactSupport g) (p : ∀ y, 0 ≤ g y) (x : Config n) :
    |(f ⋆[mul ℝ ℝ] g) x| ≤ M * ∫ z, g z := by
  rw [convolution_mul,← integral_sub_left_eq_self g volume x,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (k.convolutionExists_right (mul ℝ ℝ) i.locallyIntegrable c x).abs
    ((c.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (k.comp_homeomorph (Homeomorph.subLeft x)) |>.const_mul M) ?_)
  filter_upwards [b] with y hy
  simp only [abs_mul,abs_of_nonneg (p _)]
  exact mul_le_mul_of_nonneg_right hy (p _)

theorem moll_bound {M : ℝ} (i : Integrable f) (b : ∀ᵐ y, |f y| ≤ M) (x : Config n) :
    |mollify m f x| ≤ M := by
  simpa only [kernel_one,mul_one,mollify] using
    conv_le i b (kernel_smooth m).continuous (kernel_compact m) (kernel_nn m) x

theorem moll_mul_int (i : Integrable f) (d : Continuous w) (k : HasCompactSupport w) :
    Integrable (fun x => w x * f x) := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuous d
  exact i.bdd_mul d.aestronglyMeasurable (ae_of_all _ h)

def remainder (l : Label n) (m : ℕ) (w f : Config n → ℝ) (x : Config n) :=
  tangent l (mollify m (fun y => w y * f y)) x - w x * tangent l (mollify m f) x

theorem tangent_repr (i : Integrable f) (x : Config n) :
    tangent l (mollify m f) x = ∫ y, f y * fderiv ℝ (kernel m) (x-y) (firstV l x) := by
  unfold tangent mollify
  rw [((kernel_compact m).hasFDerivAt_convolution_right (mul ℝ ℝ)
    i.locallyIntegrable (kernel_smooth m) x).fderiv,
    convolution_precompR_apply _ i.locallyIntegrable ((kernel_compact m).fderiv ℝ)
      ((kernel_smooth m).continuous_fderiv (by decide)),convolution_mul]

theorem tangent_int (i : Integrable f) (x : Config n) :
    Integrable (fun y => f y * fderiv ℝ (kernel m) (x-y) (firstV l x)) := by
  have a : HasCompactSupport (fun z => fderiv ℝ (kernel m) z (firstV l x)) :=
    HasCompactSupport.intro ((kernel_compact m).fderiv ℝ).isCompact fun z hz =>
      by simp [image_eq_zero_of_notMem_tsupport hz]
  exact a.convolutionExists_right (mul ℝ ℝ) i.locallyIntegrable
    (((kernel_smooth m).continuous_fderiv (by decide)).clm_apply continuous_const) x



theorem rem_cont (i : Integrable f) (d : Continuous w) (k : HasCompactSupport w) :
    Continuous (remainder l m w f) :=
  (tangent_cont l (smooth m (moll_mul_int i d k))).sub
    (d.mul (tangent_cont l (smooth m i)))

theorem rem_le {C : NNReal} (i : Integrable f) (c : LipschitzWith C w)
    (k : HasCompactSupport w) (x : Config n) :
    |remainder l m w f x| ≤ (C:ℝ) * ‖firstV l x‖ *
      ((fun y => |f y|) ⋆[mul ℝ ℝ] envelope m) x := by
  have j := moll_mul_int i c.continuous k
  rw [remainder,tangent_repr l m j,tangent_repr l m i,← integral_const_mul,
    ← integral_sub (tangent_int l m j x) ((tangent_int l m i x).const_mul _),
    convolution_mul,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((tangent_int l m j x).sub ((tangent_int l m i x).const_mul _)).abs
    (((envelope_compact m).convolutionExists_right (mul ℝ ℝ)
      i.abs.locallyIntegrable (envelope_cont m) x).const_mul _) ?_)
  intro y
  have e := c.dist_le_mul y x
  rw [Real.dist_eq,dist_comm,dist_eq_norm] at e
  dsimp only
  rw [show w y * f y * fderiv ℝ (kernel m) (x-y) (firstV l x) - w x * (f y * fderiv ℝ (kernel m) (x-y) (firstV l x)) =
    (w y - w x) * f y * fderiv ℝ (kernel m) (x-y) (firstV l x) by ring,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right e (abs_nonneg _))
    (show |fderiv ℝ (kernel m) (x-y) (firstV l x)| ≤ ‖fderiv ℝ (kernel m) (x-y)‖ * ‖firstV l x‖ by
      rw [← norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  change _ = _ * (|f y| * (‖fderiv ℝ (kernel m) (x-y)‖ * ‖x-y‖))
  ring

theorem rem_sub (i : Integrable f) (j : Integrable g)
    (d : Continuous w) (k : HasCompactSupport w) (x : Config n) :
    remainder l m w (f-g) x = remainder l m w f x - remainder l m w g x := by
  have s {u v : Config n → ℝ} (a : Integrable u) (b : Integrable v) :
      tangent l (mollify m (u-v)) x = tangent l (mollify m u) x - tangent l (mollify m v) x := by
    rw [tangent_repr l m (a.sub b),tangent_repr l m a,tangent_repr l m b,
      ← integral_sub (tangent_int l m a x) (tangent_int l m b x)]
    simp only [Pi.sub_apply,sub_mul]
  unfold remainder
  rw [show (fun y => w y * (f-g) y) =
    (fun y => w y * f y) - (fun y => w y * g y) by ext; simp [mul_sub],
    s (moll_mul_int i d k) (moll_mul_int j d k),s i j]
  ring

theorem env_pos (x : Config n) : 0 ≤ envelope m x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem env_lim (i : Integrable f) :
    (∫ x, ((fun y => |f y|) ⋆[mul ℝ ℝ] envelope m) x) =
    lOne f * ∫ x : Config n, envelope 0 x := by
  rw [integral_convolution _ i.abs (envelope_int m),envelope_mass]
  rfl

end KacLandau.Barrier.Entropy.Root.Uniqueness
end

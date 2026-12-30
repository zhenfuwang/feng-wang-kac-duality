import KacLandau.HierarchyProjectionField
import KacLandau.AppendixNextKernel

/-! # Cartesian mollification of localized fields in Lemma 4.5

The radial kernel on configuration space has unit mass. Its derivative
times the distance to the origin has scale-independent integral.
These two facts give a uniform squared norm estimate for the commutator
of a Lipschitz diffusion coefficient with a mollified derivative.
-/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w : Config n → ℝ} {C : ℝ≥0}

def square (f : Config n → ℝ) := ∫ x, f x ^ 2

theorem square_nn (f : Config n → ℝ) : 0 ≤ square f :=
  integral_nonneg fun _ => sq_nonneg _

local instance : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
    (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
    (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩

theorem convolution_sq_le (p : MemLp f 2 volume)
    (d : Continuous g) (k : HasCompactSupport g) (r : ∀ x, 0 ≤ g x) (x : Config n) :
    ((f ⋆[mul ℝ ℝ] g) x)^2 ≤
      ((fun y => f y ^ 2) ⋆[mul ℝ ℝ] g) x * ∫ y, g y := by
  let R (y : Config n) := √(g (x-y))
  have m : Continuous R := (d.comp (continuous_const.sub continuous_id)).sqrt
  have e (y) : R y ^ 2 = g (x-y) := Real.sq_sqrt (r _)
  have h : MemLp R 2 volume := by
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    simp only [e]
    exact (d.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (k.comp_homeomorph (Homeomorph.subLeft x))
  have u : MemLp (fun y => f y * R y) 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (p.aestronglyMeasurable.mul m.aestronglyMeasurable)).mpr
    simp only [Pi.mul_apply,mul_pow,e]
    exact k.convolutionExists_right (mul ℝ ℝ) p.integrable_sq.locallyIntegrable d x
  have t := sq_of_abs (Frame.pairing_bound u h)
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at t
  simp only [mul_assoc,← sq,mul_pow,e,integral_sub_left_eq_self] at t
  exact t

theorem convolution_bound (i : Integrable f) (p : MemLp f 2 volume)
    (d : Continuous g) (k : HasCompactSupport g) (r : ∀ x, 0 ≤ g x) :
    MemLp (f ⋆[mul ℝ ℝ] g) 2 volume ∧
    square (f ⋆[mul ℝ ℝ] g) ≤ square f * (∫ y, g y)^2 := by
  have j : Integrable g := d.integrable_of_hasCompactSupport k
  have c := k.continuous_convolution_right (mul ℝ ℝ) i.locallyIntegrable d
  have u := (p.integrable_sq.integrable_convolution (mul ℝ ℝ) j).mul_const (∫ y, g y)
  have b := convolution_sq_le p d k r
  have t := u.mono_nonneg (c.pow 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ b)
  refine ⟨(memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr t,
    (integral_mono t u b).trans_eq ?_⟩
  rw [integral_mul_const,integral_convolution _ p.integrable_sq j,mul_apply',mul_assoc,← sq]
  rfl

theorem moll_bound_sq (m : ℕ) (i : Integrable f) (p : MemLp f 2 volume) :
    MemLp (mollify m f) 2 volume ∧ square (mollify m f) ≤ square f := by
  simpa only [mollify,kernel_one,one_pow,mul_one] using
    convolution_bound i p (kernel_smooth m).continuous (kernel_compact m) (kernel_nn m)

theorem kernel_two (m : ℕ) : ContDiff ℝ 2 (kernel m : Config n → ℝ) :=
  (((ballBump m).contDiff.comp energy_smooth).of_le (by norm_cast)).div_const _

theorem moll_two (m : ℕ) (i : Integrable f) : ContDiff ℝ 2 (mollify m f) :=
  (kernel_compact m).contDiff_convolution_right (mul ℝ ℝ) i.locallyIntegrable (kernel_two m)

theorem dir_compact (e : Config n) (k : HasCompactSupport f) : HasCompactSupport (dir e f) :=
  (k.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A e) (by simp)

theorem conv_deriv (e : Config n) (i : Integrable f) (d : ContDiff ℝ 1 g)
    (k : HasCompactSupport g) :
    dir e (f ⋆[mul ℝ ℝ] g) = f ⋆[mul ℝ ℝ] (dir e g) := by
  funext x
  rw [dir,(k.hasFDerivAt_convolution_right (mul ℝ ℝ) i.locallyIntegrable d x).fderiv,
    convolution_precompR_apply _ i.locallyIntegrable (k.fderiv ℝ)
      (d.continuous_fderiv (by decide))]
  rfl

theorem conv_twice (e v : Config n) (m : ℕ) (i : Integrable f) :
    dir e (dir v (mollify m f)) =
      f ⋆[mul ℝ ℝ] (dir e (dir v (kernel m))) := by
  rw [mollify,conv_deriv v i (kernel_smooth m) (kernel_compact m)]
  exact conv_deriv e i (dir_d v (kernel_two m)) (dir_compact _ (kernel_compact m))

def comm (e : Config n) (m : ℕ) (w f : Config n → ℝ) (x : Config n) :=
  dir e (mollify m (fun y => w y * f y)) x - w x * dir e (mollify m f) x

theorem comm_le (e : Config n) (m : ℕ) (i : Integrable f)
    (j : Integrable (fun y => w y * f y)) (h : LipschitzWith C w) (x : Config n) :
    |comm e m w f x| ≤ (C:ℝ) * ‖e‖ *
      ((fun y => |f y|) ⋆[mul ℝ ℝ] Uniqueness.envelope m) x := by
  have k := dir_compact e (kernel_compact m)
  have d := (dir_d e (kernel_two m)).continuous
  have t (u : Config n → ℝ) (a : Integrable u) :
      Integrable (fun y => u y * dir e (kernel m) (x-y)) :=
    k.convolutionExists_right (μ := volume) (mul ℝ ℝ) a.locallyIntegrable d x
  unfold comm mollify
  rw [conv_deriv e j (kernel_smooth m) (kernel_compact m),
    conv_deriv e i (kernel_smooth m) (kernel_compact m),convolution_mul,convolution_mul,
    ← integral_const_mul,← integral_sub (t _ j) ((t _ i).const_mul _),convolution_mul,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((t _ j).sub ((t _ i).const_mul _)).abs
    (((envelope_compact m).convolutionExists_right (mul ℝ ℝ)
      i.abs.locallyIntegrable (envelope_cont m) x).const_mul _) ?_)
  intro y
  have u := h.dist_le_mul y x
  rw [Real.dist_eq,dist_comm,dist_eq_norm] at u
  dsimp only
  rw [show w y * f y * dir e (kernel m) (x-y) - w x * (f y * dir e (kernel m) (x-y)) =
    (w y - w x) * f y * dir e (kernel m) (x-y) by ring,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right u (abs_nonneg _))
    (show |dir e (kernel m) (x-y)| ≤ ‖fderiv ℝ (kernel m) (x-y)‖ * ‖e‖ by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  change _ = _ * (|f y| * (‖fderiv ℝ (kernel m) (x-y)‖ * ‖x-y‖))
  ring

def commConstant (C : ℝ≥0) (e : Config n) :=
  ((C:ℝ) * ‖e‖ * ∫ x : Config n, Uniqueness.envelope 0 x)^2

theorem comm_bound (e : Config n) (m : ℕ) (i : Integrable f) (p : MemLp f 2 volume)
    (j : Integrable (fun y => w y * f y)) (h : LipschitzWith C w) :
    MemLp (comm e m w f) 2 volume ∧ square (comm e m w f) ≤ commConstant C e * square f := by
  obtain ⟨a,b⟩ := convolution_bound i.abs p.abs (envelope_cont m) (envelope_compact m) (env_pos m)
  have c : Continuous (comm e m w f) := (dir_d e (moll_two m j)).continuous.sub
    (h.continuous.mul (dir_d e (moll_two m i)).continuous)
  have dom (x) : (comm e m w f x)^2 ≤ ((C:ℝ)*‖e‖)^2 *
      (((fun y => |f y|) ⋆[mul ℝ ℝ] Uniqueness.envelope m) x)^2 :=
    (sq_of_abs (comm_le e m i j h x)).trans_eq (mul_pow _ _ _)
  have y := a.integrable_sq.const_mul (((C:ℝ)*‖e‖)^2)
  have z := y.mono_nonneg (c.pow 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ dom)
  refine ⟨(memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr z,
    (integral_mono z y dom).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq ?_
  simp only [square,commConstant,sq_abs,envelope_mass]
  ring

end KacLandau.Hierarchy.Bridge.Moll
end

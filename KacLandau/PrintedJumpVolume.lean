import KacLandau.PrintedJumpProfile
import KacLandau.HardAngularBasic
import KacLandau.ParabolicKernel

/-! # Six-dimensional volume of the active strip

Contract a bounded sublevel set of the relative speed. The contraction
lies strictly below the strip, so the change in volume bounds the strip.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard
open scoped Pointwise

theorem speed_scale (a : ℝ) (x : Config 2) : s (a • x) = a^2 * s x := by
  have e : z (a • x) = a • z x := by simp [z,smul_sub]
  rw [s,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,s]

def layer (R h : ℝ) := {x : Config 2 | energy x ≤ R ∧ s x ∈ Icc (1-2*h) (1+2*h)}

theorem layer_volume {R h : ℝ} (p : 0 < h) (q : h ≤ 1/8) :
    volume.real (layer R h) ≤ (24 * volume.real (shell 2 R)) * h := by
  let D := shell 2 R ∩ {x : Config 2 | s x ≤ 1+2*h}
  let a := 1 - 4*h
  have d : IsCompact D := (shell_compact 2 R).inter_right
    (isClosed_le s_smooth.continuous continuous_const)
  have ap : 0 < a := by unfold a; linarith
  have al : a ≤ 1 := by unfold a; linarith
  have e : a^2 ≤ a := by nlinarith
  have u : a^2 * (1+2*h) < 1-2*h := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    unfold a
    nlinarith
  have sub : a • D ⊆ D := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    change energy (a • x) ≤ R ∧ s (a • x) ≤ 1+2*h
    rw [Heat.energy_smul,speed_scale]
    exact ⟨(mul_le_of_le_one_left (energy_nn x) (e.trans al)).trans hx,
      (mul_le_of_le_one_left (sq_nonneg _) (e.trans al)).trans hx'⟩
  have cut : layer R h ⊆ D \ (a • D) := by
    rintro x ⟨hx,k,l⟩
    refine ⟨⟨hx,l⟩,?_⟩
    rintro ⟨y,⟨_,z⟩,eq⟩
    rw [← eq,speed_scale] at k
    exact u.not_ge (k.trans (mul_le_mul_of_nonneg_left z (sq_nonneg _)))
  have v : MeasurableSet (a • D) :=
    (d.image (show Continuous (fun x : Config 2 => a • x) by fun_prop)).measurableSet
  have w : volume.real (a • D) = a^6 * volume.real D := by
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume ap.le,Heat.rank_cfg,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  refine (measureReal_mono cut (measure_ne_top_of_subset sdiff_subset d.measure_lt_top.ne)).trans ?_
  rw [measureReal_sdiff sub v d.measure_lt_top.ne,w,← one_sub_mul]
  have z : 1 - a^6 ≤ 24*h := by
    have t := one_add_mul_le_pow (show -2 ≤ -(4*h) by linarith) 6
    norm_num at t
    unfold a
    rw [sub_eq_add_neg (1:ℝ) (4*h)]
    linarith
  refine (mul_le_mul_of_nonneg_right z measureReal_nonneg).trans ?_
  have f : volume.real D ≤ volume.real (shell 2 R) :=
    measureReal_mono inter_subset_left (shell_compact 2 R).measure_lt_top.ne
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 24*h)).trans_eq (by ring)

theorem strip_integral_bound {R h K : ℝ} (p : 0 < h) (q : h ≤ 1/8)
    {g : Config 2 → ℝ} (b : ∀ x, |g x| ≤ K)
    (e : ∀ x, x ∉ layer R h → g x = 0) :
    |∫ x, g x| ≤ K * ((24 * volume.real (shell 2 R)) * h) := by
  have s : layer R h ⊆ shell 2 R := fun _ hx => hx.1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e,← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const
    ((measure_mono s).trans_lt (shell_compact 2 R).measure_lt_top) (fun x _ => b x)).trans
      (mul_le_mul_of_nonneg_left (layer_volume p q) ((abs_nonneg _).trans (b 0)))

end KacLandau.Appendix.Printed
end

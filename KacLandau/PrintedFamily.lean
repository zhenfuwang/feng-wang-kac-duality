import KacLandau.PrintedVirial
import KacLandau.PrintedData

/-! # The fixed input law, kernel and cutoff throughout the approximation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Barrier ContinuousLinearMap
open scoped Convolution

structure Kernel (η : PDF Velocity) : Prop where
  smooth : ContDiff ℝ ∞ η.val
  compact : HasCompactSupport η.val
  support : Function.support η.val ⊆ Metric.ball 0 1
  radial : ∀ x y, ‖x‖ = ‖y‖ → η x = η y

structure Cut (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  trunc : Truncation χ
  zero : ∀ r ≤ 1, χ r = 0
  bounded : ∀ n : ℕ, ∃ C : ℝ, ∀ x, |iteratedDeriv n χ x| ≤ C

variable {η : PDF Velocity} {χ : ℝ → ℝ} {ε γ T : ℝ}

def convolved (k : Kernel η) (P : PDF Velocity) (p : 0 < ε) : PDF Velocity where
  val := P.val ⋆[mul ℝ ℝ] (HardScale.dilate p η).val
  meas := ((HardScale.dilate_compact p k.compact).continuous_convolution_right
    (mul ℝ ℝ) P.int.locallyIntegrable (HardScale.dilate_smooth p k.smooth).continuous).measurable
  nonneg x := integral_nonneg fun v => mul_nonneg (P.nonneg v) ((HardScale.dilate p η).nonneg _)
  int := P.int.integrable_convolution (mul ℝ ℝ) (HardScale.dilate p η).int
  mass := by
    rw [integral_convolution _ P.int (HardScale.dilate p η).int,P.mass,PDF.mass]
    exact one_mul _

theorem convolved_apply (k : Kernel η) (P : PDF Velocity) (p : 0 < ε) (v : Velocity) :
    convolved k P p v = ∫ w, P w * HardScale.dilate p η (v-w) := rfl

theorem convolved_smooth (k : Kernel η) (P : PDF Velocity) (p : 0 < ε) : ContDiff ℝ ∞ (convolved k P p).val :=
  (HardScale.dilate_compact p k.compact).contDiff_convolution_right
    (mul ℝ ℝ) P.int.locallyIntegrable (HardScale.dilate_smooth p k.smooth)

theorem convolved_bounded (k : Kernel η) (P : PDF Velocity) (p : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ v, convolved k P p v ≤ M := by
  obtain ⟨B,b⟩ := (HardScale.dilate_compact p k.compact).exists_bound_of_continuous
    (HardScale.dilate_smooth p k.smooth).continuous
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun v => ?_⟩
  rw [convolved_apply]
  refine le_trans ?_ (le_max_right _ _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (P.nonneg w) ((HardScale.dilate p η).nonneg (v-w))) (P.int.mul_const B)
    (ae_of_all _ fun w => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (b _)) (P.nonneg w))).trans ?_
  rw [integral_mul_const,P.mass,one_mul]


def initial (χ : ℝ → ℝ) (P : PDF Velocity) (k : Kernel η) (s : 0 < ε) :=
  printedInitial χ (convolved k P s).val ε

abbrev Series := ∀ ε : ℝ, 0 < ε → Path

def Family (γ : ℝ) (χ : ℝ → ℝ) (P : PDF Velocity) (k : Kernel η) (U : Series) :=
  ∀ ε (s : 0 < ε), Flow γ ε χ (U ε s) ∧ U ε s 0 = prod (initial χ P k s)

theorem initial_smooth (c : Cut χ) (P : PDF Velocity) (k : Kernel η) (s : 0 < ε) :
    ContDiff ℝ ∞ (initial χ P k s) := by
  have d := radial_smooth c.smooth c.zero ε
  exact ((convolved_smooth k P s).add contDiff_const).mul
    ((contDiff_const.sub d).add (d.mul (contDiff_id.norm_sq ℝ).neg.exp))

theorem initial_lower (c : Cut χ) (P : PDF Velocity) (k : Kernel η) (s : 0 < ε) (x : Velocity) :
    ε * Real.exp (-(‖x‖^2)) ≤ initial χ P k s x :=
  mul_le_mul (le_add_of_nonneg_left ((convolved k P s).nonneg x))
    (blend c.trunc _ _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).1
    (Real.exp_pos _).le (add_nonneg ((convolved k P s).nonneg x) s.le)

theorem family_exists (lo : -3 ≤ γ) (hi : γ ≤ 1) (c : Cut χ)
    (P : PDF Velocity) (k : Kernel η) : ∃ U, Family γ χ P k U := by
  suffices ∀ ε (s : 0 < ε), ∃ F, Flow γ ε χ F ∧
      F 0 = prod (initial χ P k s) from Classical.skolem.mp
        (show ∀ ε, ∃ V : 0 < ε → Path, ∀ s, Flow γ ε χ (V s) ∧
          V s 0 = prod (initial χ P k s) from fun ε => Classical.skolem.mp (this ε))
  intro ε s
  have d := initial_smooth c P k s
  have i : Integrable (initial χ P k s) :=
    printed_integrable c.smooth.continuous (fun r _ => c.trunc.unit r) c.trunc.far
      (convolved k P s).int s
  have u (x : Velocity) := (mul_pos s (Real.exp_pos _)).trans_le (initial_lower c P k s x)
  have m : 0 < ∫ x, initial χ P k s x := by
    refine (integral_pos_iff_support_of_nonneg (fun x => (u x).le) i).mpr ?_
    rw [show Function.support (initial χ P k s) = univ from eq_univ_of_forall
      (fun x => (u x).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  obtain ⟨M,z,w⟩ := convolved_bounded k P s
  have v (x : Velocity) : initial χ P k s x ≤ M+ε :=
    (mul_le_of_le_one_right (add_nonneg ((convolved k P s).nonneg x) s.le)
      (blend c.trunc _ _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).2).trans
        (add_le_add_left (w x) _)
  obtain ⟨j,l⟩ := prod_integral i
  obtain ⟨F,f,e,_⟩ := exists_flow lo hi s c.trunc c.smooth c.zero (prod_smooth d)
    (fun x => mul_nonneg (u _).le (u _).le) j (by rw [l]; positivity)
    (mul_pos (add_pos z s) (add_pos z s)) (fun x =>
      mul_le_mul (v _) (v _) (u _).le (add_pos z s).le)
  exact ⟨F,f,e⟩

theorem Family.diverges {U : Series} {P : PDF Velocity} {k : Kernel η}
    (f : Family γ χ P k U) (c : Cut χ) (q : 0 < T) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : 0 < ε, ∀ t ∈ Icc 0 T,
      ENNReal.ofReal L < rawFisher (U ε s t) := by
  filter_upwards [uniform_divergence q L] with ε e
  exact fun s => e c.smooth.continuous (fun r hr => c.zero r hr.2)
    (fun r _ => c.trunc.unit r) c.trunc.far (convolved k P s) (f ε s).1 (f ε s).2

end KacLandau.Appendix.Printed
end

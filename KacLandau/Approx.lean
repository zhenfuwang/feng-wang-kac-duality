import KacLandau.Product
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Bounded tests, weak limits and a time grid

We fix one ultrafilter extending the Fréchet filter. This allows simultaneous
limits of bounded scalar pairings, without any assertion that the approximating
densities converge in norm.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace KacLandau

abbrev subnet : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem subnet_le : subnet ≤ atTop := Ultrafilter.of_le _

theorem bounded_subnet {a : ℕ → ℝ} {C : ℝ} (h : ∀ m, |a m| ≤ C) :
    Tendsto a subnet (𝓝 (limUnder subnet a)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map a)
    (show ∀ᶠ m in subnet, a m ∈ Icc (-C) C from .of_forall fun m => abs_le.mp (h m))
  exact ⟨x,hx⟩

structure Grid where
  step : ℕ → ℝ
  pos : ∀ m, 0 < step m
  small : Tendsto step atTop (𝓝 0)

namespace Grid
variable (g : Grid)

def count (m : ℕ) (t : ℝ) := ⌊t / g.step m⌋₊

def time (m k : ℕ) := (k:ℝ) * g.step m

@[simp] theorem count_zero (m : ℕ) : g.count m 0 = 0 := by simp [count]

theorem time_lim {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => g.time m (g.count m t)) subnet (𝓝 t) := by
  have h := tendsto_const_nhds (x := t) |>.sub (g.small.mono_left subnet_le)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro m
    have a := (div_lt_iff₀ (g.pos m)).mp (Nat.lt_floor_add_one (t / g.step m))
    unfold time count
    linarith
  · intro m
    exact (le_div_iff₀ (g.pos m)).mp (Nat.floor_le (div_nonneg ht (g.pos m).le))

end Grid

variable {X : Type*} [MeasureSpace X]

def lOne (f : X → ℝ) := ∫ x, |f x|

theorem lOne_nn (f : X → ℝ) : 0 ≤ lOne f := integral_nonneg fun _ => abs_nonneg _

def pair (f : X → ℝ) (w : Test X) := ∫ x, f x * w x

theorem pair_le {f : X → ℝ} (hf : Integrable f) (w : Test X) : |pair f w| ≤ lOne f := by
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hf.abs ?_)
  refine ae_of_all _ fun x => ?_
  change |f x * w x| ≤ |f x|
  rw [abs_mul,abs_of_nonneg (w.nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (w.le_one _)

theorem pair_sub {f h : X → ℝ} (hf : Integrable f) (hh : Integrable h) (w : Test X) :
    pair (f - h) w = pair f w - pair h w := by
  simp only [pair,Pi.sub_apply,sub_mul,integral_sub (w.mul hf) (w.mul hh)]

theorem pair_diff {f h : X → ℝ} (hf : Integrable f) (hh : Integrable h) (w : Test X) :
    |pair f w - pair h w| ≤ lOne (f - h) := by
  rw [← pair_sub hf hh]
  exact pair_le (hf.sub hh) w

theorem pair_mul (c : ℝ) (f : X → ℝ) (w : Test X) :
    pair (c • f) w = c * pair f w := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem lOne_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {f : E → ℝ}
    (hf : Integrable f) {ε : ℝ} (he : 0 < ε) :
    ∃ h : E → ℝ, HasCompactSupport h ∧ ContDiff ℝ ∞ h ∧ lOne (f-h) ≤ ε := by
  obtain ⟨h,k,d,b⟩ := MemLp.exist_eLpNorm_sub_le (by simp) le_rfl (memLp_one_iff_integrable.mpr hf) he
  refine ⟨h,k,d,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm] at b
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_ofReal he.le,← integral_norm_eq_lintegral_enorm
    (hf.sub (d.continuous.integrable_of_hasCompactSupport k)).aestronglyMeasurable] at a
  simpa only [Real.norm_eq_abs,lOne] using a

end KacLandau
end

import KacLandau.Density
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integrability and comparison of information content

The convention at zero has no effect, since every comparison is weighted
by a density. An exponential reference density controls the lower tail.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace KacLandau

theorem log_weight_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]; exact hy.le
  rw [← Real.log_div hy.ne' h.ne']
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self (div_nonneg hy.le hx)) hx).trans_eq
    (mul_div_cancel₀ _ h.ne')

theorem log_compare {x y d : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hd : 0 < d) (s : ℝ) :
    x * |log x / d - s| ≤ y * |log y / d - s| + y / d := by
  rcases hx.eq_or_lt with x₀ | x₀
  · rw [← x₀, zero_mul]
    have hy := hx.trans h
    positivity
  have hy := x₀.trans_le h
  have hl := log_weight_le x y hx hy
  have l : x * ((log y - log x)/d) ≤ y/d := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl hd.le
  have r : |log x/d - s| ≤ |log y/d - s| + (log y - log x)/d := by
    calc
      _ = |(log y/d - s) - (log y - log x)/d| := by congr 1; ring
      _ ≤ _ := by
        have hn := div_nonneg (sub_nonneg.mpr (log_le_log x₀ h)) hd.le
        simpa only [abs_of_nonneg hn] using abs_sub (log y/d-s) ((log y-log x)/d)
  refine (mul_le_mul_of_nonneg_left r hx).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _)) l

theorem log_clip {x d K a y s : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (hK : 1 ≤ K) (ha : 0 ≤ a) (hy : 0 < y)
    (upper : log x / d - s ≤ K) (lower : s - K ≤ (log y + a)/d) :
    x * |log x / d - s| ≤ K * (x * min 1 |log x / d - s|) + x * a / d + y / d := by
  by_cases b : |log x / d - s| ≤ 1
  · rw [min_eq_right b]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity) hK) (by positivity))
      (by positivity)
  rw [min_eq_left (le_of_not_ge b), mul_one]
  rcases le_total s (log x / d) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
    rw [mul_comm K]; gcongr
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp lower) hx
  field_simp
  nlinarith [log_weight_le x y hx hy]

def infoTest (d s : ℝ) {X : Type*} [MeasureSpace X] (P Q : PDF X) : Test X where
  val x := if Q x ≤ P x then min 1 |log (P x) / d - s| else 0
  meas := by
    simp_rw [← Real.norm_eq_abs]
    exact Measurable.ite (measurableSet_le Q.meas P.meas)
      (measurable_const.min ((P.meas.log.div_const _).sub measurable_const).norm) measurable_const
  bound x := by
    split
    · exact ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩
    · exact ⟨le_rfl,zero_le_one⟩

namespace PDF
variable {X : Type*} [MeasureSpace X]

def entropy (f : PDF X) := ∫ x, f x * log (f x)

theorem entropy_eq (f : PDF X) : f.entropy = ∫ x, log (f x) ∂f.prob := (f.expect _).symm

theorem log_int (f : PDF X) {M : ℝ} (hm : 1 ≤ M) (hf : ∀ᵐ x, f x ≤ M)
    {W : X → ℝ} (hn : ∀ x, 0 ≤ W x) (hw : Integrable W f.prob)
    (he : Integrable (fun x => exp (-W x))) :
    Integrable (fun x => log (f x)) f.prob := by
  apply f.expect_int.mpr
  apply (((f.int.mul_const (log M)).add (f.expect_int.mp hw)).add he).mono'
    (f.meas.mul f.meas.log).aestronglyMeasurable
  filter_upwards [hf] with x hx
  have z := f.nonneg x
  have l := log_weight_le (f x) (exp (-W x)) z (exp_pos _)
  rw [log_exp] at l
  simp only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg z]
  have g := mul_nonneg z (log_nonneg hm)
  have t := mul_nonneg z (hn x)
  rcases z.eq_or_lt with e | e
  · simp [← e,(exp_pos _).le]
  rcases le_total 0 (log (f x)) with u | u
  · rw [abs_of_nonneg u]
    linarith [mul_le_mul_of_nonneg_left (log_le_log e hx) z, exp_pos (-W x)]
  · rw [abs_of_nonpos u]
    linarith

theorem info_upper (P Q : PDF X) {d : ℝ} (hd : 0 < d) (s : ℝ) (x : X) :
    Q x * infoTest d s P Q x ≤ Q x * |log (Q x) / d - s| + P x / d := by
  unfold infoTest
  dsimp only
  have p := P.nonneg x
  have q := Q.nonneg x
  split
  next h =>
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) q).trans ?_
    rcases q.eq_or_lt with e | e
    · rw [← e]; simp [div_nonneg p hd.le]
    have g := log_weight_le (Q x) (P x) q (e.trans_le h)
    have t := div_nonneg (sub_nonneg.mpr (log_le_log e h)) hd.le
    have a : |log (P x) / d - s| ≤ |log (Q x) / d - s| + (log (P x)-log (Q x))/d := by
      rw [show log (P x)/d - s = (log (Q x)/d - s)+(log (P x)-log (Q x))/d by ring]
      simpa only [abs_of_nonneg t] using abs_add_le (log (Q x)/d - s) ((log (P x)-log (Q x))/d)
    refine (mul_le_mul_of_nonneg_left a q).trans ?_
    rw [mul_add, ← mul_div_assoc]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right g hd.le)
  next => rw [mul_zero]; positivity

theorem info_bound (P Q : PDF X) {d K a y s : ℝ} (hd : 0 < d)
    (hK : 1 ≤ K) (ha : 0 ≤ a) (hy : 0 < y) (x : X)
    (upper : log (P x) / d - s ≤ K) (lower : s - K ≤ (log y + a)/d) :
    P x * |log (P x) / d - s| ≤
      K * (P x * infoTest d s P Q x) + P x * a / d + y / d +
      Q x * |log (Q x) / d - s| + Q x / d := by
  have p := P.nonneg x
  have q := Q.nonneg x
  unfold infoTest
  dsimp only
  split
  next h =>
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (log_clip p hd hK ha hy upper lower) (by positivity)) (by positivity)
  next h =>
    rw [mul_zero,mul_zero,zero_add]
    exact (log_compare p (le_of_not_ge h) hd s).trans
      (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)

end PDF
end KacLandau
end

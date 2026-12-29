import KacLandau.Schedule
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exact centered differences by two applications of the mean value theorem -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

def centered (g : ℝ → ℝ) (h : ℝ) := (g h + g (-h) - 2 * g 0) / h^2

theorem centered_exists {g p q : ℝ → ℝ} (d : ∀ s, HasDerivAt g (p s) s)
    (e : ∀ s, HasDerivAt p (q s) s) {h : ℝ} (hh : 0 < h) :
    ∃ t, |t| < h ∧ centered g h = q t := by
  let a (s : ℝ) := g s + g (-s)
  have da (s : ℝ) : HasDerivAt a (p s - p (-s)) s := by
    have b := (d s).add ((d (-s)).comp s (hasDerivAt_id' s).neg)
    rw [mul_neg_one,← sub_eq_add_neg] at b
    exact b
  have db (s : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2*s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  obtain ⟨r,hr,m⟩ := exists_ratio_hasDerivAt_eq_ratio_slope a (fun s => p s - p (-s)) hh
    (continuousOn_of_forall_continuousAt (fun s _ => (da s).continuousAt)) (fun s _ => da s)
    (fun s => s^2) (fun s => 2*s)
    (continuousOn_of_forall_continuousAt (fun s _ => (db s).continuousAt)) (fun s _ => db s)
  obtain ⟨t,ht,j⟩ := exists_hasDerivAt_eq_slope p q (neg_lt_self hr.1)
    (continuousOn_of_forall_continuousAt (fun s _ => (e s).continuousAt)) (fun s _ => e s)
  refine ⟨t,(abs_lt.mpr ht).trans hr.2,?_⟩
  rw [j,centered,div_eq_div_iff (by positivity) (by linarith [hr.1])]
  simp only [a,neg_zero] at m
  linarith

theorem centered_lim {g p q : ℝ → ℝ} (d : ∀ s, HasDerivAt g (p s) s)
    (e : ∀ s, HasDerivAt p (q s) s) (k : ContinuousAt q 0) :
    Tendsto (fun m => centered g (radius m)) atTop (𝓝 (q 0)) := by
  choose t b h using fun m => centered_exists d e (radius_pos m)
  have h0 := (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun m => abs_nonneg (t m)) (fun m => (b m).le) radius_lim)
  exact (k.tendsto.comp h0).congr fun m => (h m).symm

end KacLandau
end

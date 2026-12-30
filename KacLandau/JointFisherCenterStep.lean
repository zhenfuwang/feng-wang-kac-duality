import KacLandau.JointFisherCenter

/-! # Contraction under the exact truncated step by dominated convergence -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open Finset
variable (γ : ℝ) (m k : ℕ)
variable {u : Velocity} {f g f' g' : Config n → ℝ}

theorem Jet.contraction (h : Jet u f g) (b : P.shiftFisher u ≠ ⊤) :
    (∫ x, (batch γ m n).apply (payoff f g) x ∂P.prob) ≤ (P.shiftFisher u).toReal := by
  obtain ⟨C,c⟩ := h.cont.bounded_above_of_compact_support h.compact
  let B (k) := smoothBatch γ m k n
  have i (k) : Integrable ((B k).apply (payoff f g)) P.prob := by
    have d : Measurable ((B k).apply (payoff f g)) :=
      h.cont.measurable.add (Finset.measurable_fun_sum _ fun j _ =>
        ((B k).edges j).measurable h.cont.measurable)
    exact (integrable_const C).mono' d.aestronglyMeasurable
      (ae_of_all _ fun x => bound (B k) c x)
  have a := tendsto_integral_of_dominated_convergence (μ := P.prob)
    (fun _ => C) (fun k => (i k).1) (integrable_const C)
    (fun k => ae_of_all _ fun x => bound (B k) c x)
    (ae_of_all _ fun x => batch_tendsto γ m (payoff f g) x)
  refine le_of_tendsto a (Eventually.of_forall fun k => ?_)
  have e := h.step γ m k
  exact (integral_mono (i k) (e.int P) (concave (B k) f g)).trans (e.le b)

end JointFisher.Center
open JointFisher.Center

variable (γ : ℝ) (u : Velocity)

theorem PDF.same_shiftFisher (h : P.prob = Q.prob) : P.shiftFisher u = Q.shiftFisher u := by
  rw [PDF.shiftFisher,PDF.shiftFisher,h]

namespace Scheme.Start
variable (a : Scheme.Start P M)

theorem iterate_integral (m k : ℕ) (f : Config n → ℝ) :
    (∫ x, f x ∂(a.iterateLaw γ m k).prob) =
      M * pair f ((collisions γ n).atStep m k a.test) := by
  rw [PDF.expect,pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [iterateLaw]
    ring)

theorem iterate_shiftFisher_step (m k : ℕ) :
    (a.iterateLaw γ m (k+1)).shiftFisher u ≤ (a.iterateLaw γ m k).shiftFisher u := by
  by_cases h : (a.iterateLaw γ m k).shiftFisher u = ⊤
  · rw [h]; exact le_top
  apply iSup_le
  intro v
  rw [ENNReal.ofReal_le_iff_le_toReal h,a.iterate_integral,Scheme.atStep,
    Function.iterate_succ_apply']
  have b := v.ok.contraction γ m h
  rw [a.iterate_integral,(batch γ m n).dual
    (v.ok.cont.integrable_of_hasCompactSupport v.ok.compact)] at b
  exact b

theorem iterate_shiftFisher (m k : ℕ) :
    (a.iterateLaw γ m k).shiftFisher u ≤ P.shiftFisher u := by
  induction k with
  | zero =>
    refine iSup_le (fun v : Probe u n => ?_)
    rw [a.iterate_integral,Scheme.atStep,Function.iterate_zero_apply,← a.expect]
    exact le_iSup (fun w : Probe u n => ENNReal.ofReal (∫ x, payoff w.test w.slope x ∂P.prob)) v
  | succ k ih => exact (a.iterate_shiftFisher_step γ u m k).trans ih

end Scheme.Start

end KacLandau
end

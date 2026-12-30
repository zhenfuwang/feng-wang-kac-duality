import KacLandau.ParabolicState
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Strong time regularity of the limiting densities

The zero-th limit agrees with the original density by testing every
finite-volume set. Thus the smooth Hilbert curve represents the actual
solution at every positive time, with a bound for each strong derivative.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {S : Scheme E} {P : PDF E} {M : ℝ}
  (a : Scheme.Start P M) (h : S.Reversible)

variable {a h} {V : ℕ → ℝ → Space E} {t : ℝ} {F : ℝ → PDF E}

theorem state_expect {f : E → ℝ} (d : S.Dense) (i : Integrable f) (j : MemLp f 2)
    (p : 0 ≤ t) (l : Scheme.Limit a h t (F t)) :
    Tendsto (fun m => ⟪evaluate S.toGrid (state a h) m 0 t,j.toLp f⟫) subnet
      (𝓝 (∫ y, F t y * f y)) := by
  have z := l.forward_l2 i j
  rw [(F t).expect] at z
  rw [z]
  refine ((even_sample d i a.test p).const_mul M).congr fun m => ?_
  rw [evaluate,iter_zero,state,l2_prod,pair,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [law,index]
  ring

theorem hilbert_pair (u : Space E) {f : E → ℝ} (j : MemLp f 2) :
    ⟪u,j.toLp f⟫ = ∫ y, u y * f y := by
  rw [L2.inner_def]
  exact integral_congr_ae (j.coeFn_toLp.mono fun _ h => by simp only [Real.inner_apply,h])

theorem identify [SigmaFinite (volume : Measure E)]
    (c : Cluster S.toGrid (state a h) V) (d : S.Dense)
    (p : 0 < t) (l : Scheme.Limit a h t (F t)) :
    (V 0 t : E → ℝ) =ᵐ[volume] (F t).val := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ q => ?_)
    (fun _ _ _ => (F t).int.integrableOn) (fun s m q => ?_)
  · have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [q]⟩
    exact ((Lp.memLp (V 0 t)).restrict s).integrable (by norm_num)
  · let f := s.indicator (fun _ => (1:ℝ))
    have i : Integrable f := (integrable_indicator_iff m).mpr (integrableOn_const q.ne)
    have j : MemLp f 2 := memLp_indicator_const _ m _ (.inr q.ne)
    have z := tendsto_nhds_unique (c 0 t p (j.toLp f)) (state_expect d i j p.le l)
    rw [hilbert_pair] at z
    simpa only [f,← indicator_mul_right,mul_one,integral_indicator m] using z

structure Strong (M : ℝ) (F : ℝ → PDF E) (V : ℕ → ℝ → Space E) : Prop where
  density : ∀ t > 0, (V 0 t : E → ℝ) =ᵐ[volume] (F t).val
  smooth : ∀ r, ContDiffOn ℝ ∞ (V r) (Ioi 0)
  derivative : ∀ r t, 0 < t → HasDerivAt (V r) (V (r+1) t) t
  bound : ∀ r t, 0 < t → ‖V r t‖ ≤ ((2*r:ℝ)/t)^r * √M

theorem strong [SigmaFinite (volume : Measure E)] (d : S.Dense)
    (l : ∀ s, Scheme.Limit a h s (F s)) : ∃ V, Strong M F V := by
  have u := trajectory a h
  obtain ⟨W,c⟩ := u.cluster S.toGrid
  exact ⟨W,fun _ p => identify c d p (l _),c.smooth u,
    fun r _ p => c.deriv u r p,fun r _ p => c.bound u r p⟩

end KacLandau.Parabolic
end

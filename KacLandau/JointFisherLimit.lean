import KacLandau.JointFisherStep

/-! # Lower semicontinuity and passage from the discrete rotations to weak limits -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


open JointFisher

/-- Closedness of every Fisher sublevel for convergence against compactly
supported continuous functions. No uniform moment bound is required. -/
theorem PDF.jointFisher_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {G : ι → PDF (Config n)} {C : ENNReal}
    (h : ∀ g : Config n → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ x, g x ∂(G i).prob) l (𝓝 (∫ x, g x ∂Q.prob)))
    (b : ∀ᶠ i in l, (G i).jointFisher ≤ C) : Q.jointFisher ≤ C := by
  refine iSup_le (fun v : Field n => ?_)
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    (h _ (integrand_cont v) (integrand_support v))) ?_
  filter_upwards [b] with i hi
  exact le_trans (le_iSup (fun w : Field n =>
    ENNReal.ofReal (∫ x, integrand w x ∂(G i).prob)) v) hi

namespace Scheme.Start
variable (a : Scheme.Start P M)

theorem iterate_pair (m k : ℕ) (v : Field n) :
    (∫ x, integrand v x ∂(a.iterateLaw 0 m k).prob) =
      M * pair (integrand v) ((collisions 0 n).atStep m k a.test) := by
  rw [PDF.expect,pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [iterateLaw]
    ring)

theorem iterate_jointFisher_step (m k : ℕ) :
    (a.iterateLaw 0 m (k+1)).jointFisher ≤ (a.iterateLaw 0 m k).jointFisher := by
  by_cases h : (a.iterateLaw 0 m k).jointFisher = ⊤
  · rw [h]; exact le_top
  apply iSup_le
  intro v
  rw [ENNReal.ofReal_le_iff_le_toReal h,a.iterate_pair,mul_comm,← le_div_iff₀ a.pos,
    Scheme.atStep,Function.iterate_succ_apply']
  refine step_le m (fun w => ?_) v
  rw [le_div_iff₀ a.pos,mul_comm]
  exact (a.iterate_pair m k w).ge.trans (JointFisher.le w h)

theorem iterate_jointFisher (m k : ℕ) :
    (a.iterateLaw 0 m k).jointFisher ≤ P.jointFisher := by
  induction k with
  | zero =>
    apply iSup_le
    intro v
    rw [a.iterate_pair,Scheme.atStep,Function.iterate_zero_apply,← a.expect]
    exact le_iSup (fun w : Field n => ENNReal.ofReal (∫ x, integrand w x ∂P.prob)) v
  | succ k ih => exact (a.iterate_jointFisher_step m k).trans ih

end Scheme.Start

theorem Scheme.Limit.jointFisher_le {a : Scheme.Start P M}
    (l : Scheme.Limit a (collision_reversible 0 n) t Q) : Q.jointFisher ≤ P.jointFisher := by
  refine PDF.jointFisher_le_of_tendsto
    (G := fun m => a.evolve (collision_reversible 0 n) m t) (l := subnet)
    (fun g c d => ?_) (Eventually.of_forall fun m =>
      a.iterate_jointFisher m ((collisions 0 n).count m t))
  have i := c.integrable_of_hasCompactSupport (μ := volume) d
  rw [l.forward i]
  simp only [PDF.expect]
  exact a.forward _ _ t i

end KacLandau
end

import KacLandau.EntropyRootLocal

/-!
# Weak angular derivatives of the square root across collision diagonals

All compactly supported C¹ scalar tests are allowed, including those
that meet a collision diagonal. The angular vector field vanishes
on that diagonal. No smoothness of the density is used.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {v : ScoreSpace g} (l : Label n)

theorem remove {f : Config n → ℝ} (i : Integrable f) (z : ∀ x, ‖rel l x‖ = 0 → f x = 0) :
    Tendsto (fun k => ∫ x, localize k l x * f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((loc_smooth k l).continuous.aestronglyMeasurable.mul i.1))
    i.norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (unit k l x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (unit k l x).2
  by_cases h : ‖rel l x‖ = 0
  · simp [z x h]
  simpa only [one_mul] using (loc_lim l h).mul_const (f x)

theorem directional (lo : -3 ≤ γ) (hi : γ ≤ 1) (w : WeakScore γ g v) :
    WeakAngular l (fun x => √(g x)) (direction γ g v l) := by
  intro u d k
  have y (m) := local_root m l lo hi w u d k
  simp only [mul_assoc] at y
  have i : MemLp (fun x => √(g x)) 2 := by
    rw [memLp_two_iff_integrable_sq g.meas.sqrt.aestronglyMeasurable]
    simpa only [sq_sqrt (g.nonneg _)] using! g.int
  have j := (tangent_cont l d).memLp_of_hasCompactSupport (p := 2) (tangent_compact l k)
    (μ := (volume : Measure (Config n)))
  refine tendsto_nhds_unique (remove l (direction_test lo hi v l d.continuous k)
    (fun x h => by simp [direction,inverse,h]))
    ((remove l (i.integrable_mul j) (fun x h => ?_)).neg.congr (fun m => (y m).symm))
  simp [tangent,firstV,norm_eq_zero.mp h]

end KacLandau.Barrier.Entropy.Root
end

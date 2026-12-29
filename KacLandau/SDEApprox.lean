import KacLandau.SDEApproxContinuity

/-!
# Wiener-driven approximations to the singular particle system

Every mesh uses the same independent initial data and Wiener clock.
The limiting coordinate process satisfies the integrated martingale
identities. Compact C² tests with values in [0,1] are stochastically
continuous. This construction does not supply a continuous sample-path
modification or identify a stochastic integral with the Brownian array
of the original Cartesian SDE.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T s : ℝ}

theorem PathSolution.test_continuity (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (v : Test (Config n)) (d : ContDiff ℝ 2 v.val)
    (k : HasCompactSupport v.val) :
    TendstoInMeasure (Q : Measure (Trajectory n)) (fun t r => v (eval t r))
      (𝓝[Ici 0] s) (fun r => v (eval s r)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε e
  let μ := (Q : Measure (Trajectory n))
  have z := (a.mean_square b h lo hi p v d k).div_const (ε^2)
  rw [zero_div] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => measureReal_nonneg) fun t => ?_
  let g (q : Trajectory n) := v (eval t q) - v (eval s q)
  have c : Continuous g := (d.continuous.comp (eval_cont _)).sub
    (d.continuous.comp (eval_cont _))
  have j : Integrable (fun q => (g q)^2) μ := by
    refine (integrable_const (1:ℝ)).mono' (c.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),sq_le_one_iff_abs_le_one,abs_le]
    unfold g
    constructor <;> linarith [v.nonneg (eval t q),v.le_one (eval t q),
      v.nonneg (eval s q),v.le_one (eval s q)]
  rw [le_div_iff₀' (by positivity : 0 < ε^2)]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) j (ε^2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun q hq => ?_) (sq_nonneg _)
  change ε ≤ ‖g q‖ at hq
  change ε^2 ≤ (g q)^2
  rw [← sq_abs (g q)]
  exact pow_le_pow_left₀ e.le hq 2

theorem update_size (γ : ℝ) (m : ℕ) (x : Config n) (z : ℝ) :
    ‖update γ m x z - x‖ ≤ (2 * √(energy x)) * radius m := by
  by_cases h : ∃ r, z ∈ cell γ m r x
  · obtain ⟨r,h⟩ := h
    let u : ℝ := if r.2 then radius m else -radius m
    have y : ‖u‖ = radius m := by
      unfold u
      split <;> simp [Real.norm_of_nonneg (radius_pos m).le]
    have v (i : Fin n) : ‖x i‖ ≤ √(energy x) := Real.le_sqrt_of_sq_le (single_energy x i)
    have g : ‖rel r.1 x‖ ≤ 2 * √(energy x) :=
      (norm_sub_le _ _).trans ((add_le_add (v _) (v _)).trans_eq (two_mul _).symm)
    have d := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => hit r.1 s x) (f' := fun s => firstV r.1 (hit r.1 s x))
      (C := 2 * √(energy x)) (fun s _ => (hit_deriv _ _ _).hasDerivWithinAt)
      (fun s _ => (firstV_norm _ _).trans (by rw [norm_rel_hit]; exact g))
      convex_univ (mem_univ 0) (mem_univ u)
    rw [sub_zero,y,show hit r.1 0 x = x from collide_zero _ _ _ _ _] at d
    rw [update_hit γ m h]
    exact d
  · rw [update_idle γ m (not_exists.mp h),sub_self,norm_zero]
    exact mul_nonneg (by positivity) (radius_pos _).le

/-- The maximum possible jump tends to zero for every initial point,
uniformly over clock ticks and driving paths. -/
theorem vanishing_jumps (γ : ℝ) (x : Config n) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p k, ‖walk γ m x p (k+1) - walk γ m x p k‖ < ε := by
  have h := radius_lim.const_mul (2 * √(energy x))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds e)] with m hm
  intro p k
  rw [walk_succ]
  exact (update_size γ m _ _).trans_lt (by rw [(walk_invariants γ m x p k).2]; exact hm)

end KacLandau.SDE.Approx
end

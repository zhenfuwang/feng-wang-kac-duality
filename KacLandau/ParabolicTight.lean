import KacLandau.ParabolicConsistency

/-!
# Tightness for the viscous steps

Unlike pure rotations, the translation steps do not preserve energy shells.
The limiting derivative on a dilated radial test, however, costs at most a
constant times ε times the inverse squared radius. Reversibility transfers
the pointwise bound to the dual evolution before normalization.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk

variable {n : ℕ} {M γ ε : ℝ} {χ : ℝ → ℝ} {P : PDF (Config n)}
  {S : Scheme (Config n)} (a : Scheme.Start P M) (h : S.Reversible)

include h in
theorem estimate {f : Config n → ℝ} (i : Integrable f) {C : ℝ} (b : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    ‖M * S.value f a.test t‖ ≤ C := by
  apply le_of_tendsto' (a.forward S h t i).norm
  intro m
  rw [← (a.evolve h m t).expect]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ b)).trans_eq (by simp)

theorem static {f : Config n → ℝ} (i : Integrable f) {t : ℝ} (ht : t ≤ 0) :
    M * S.value f a.test t = ∫ x, f x ∂P.prob := by
  have z (m) : S.count m t = 0 := Nat.floor_eq_zero.mpr
    (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg ht (S.pos m).le) zero_lt_one)
  have u := S.limit i a.test t
  simp only [Scheme.atTime,z,Scheme.atStep,Function.iterate_zero_apply] at u
  rw [a.expect, tendsto_nhds_unique u tendsto_const_nhds]

include h in
theorem cutoff_bound (c : S.Consistent (regularized γ ε χ n))
    {C : ℝ} (b : ∀ y : Config n, ‖laplacian (shellCut 0) y‖ ≤ C)
    (m : ℕ) (t : ℝ) :
    ‖M * S.value (cutoff m) a.test t - ∫ x, cutoff m x ∂P.prob‖ ≤
      ‖ε‖ * (radius m ^ 2 * C) * ‖t‖ := by
  have u := c _ (cutoff_smooth m) (cutoff_compact m)
  rcases le_or_gt t 0 with ht|ht
  · have cp := (norm_nonneg _).trans (b 0)
    rw [static a u.int ht,sub_self,norm_zero]
    positivity
  obtain ⟨s,_,e⟩ := exists_hasDerivAt_eq_slope
    (fun r => M * S.value (cutoff m) a.test r)
    (fun r => M * S.value (regularized γ ε χ n (cutoff m)) a.test r) ht
    (((c.dense.cont u.int a.test).mono Icc_subset_Ici_self).const_mul M)
    (fun _ hs => (c.dense.deriv u a.test hs.1).const_mul M)
  rw [sub_zero,static a u.int le_rfl] at e
  rw [← div_le_iff₀ (norm_pos_iff.mpr ht.ne'),← norm_div,← e]
  refine estimate a h u.int' (fun y => ?_) s
  rw [regularized_cutoff,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (b _) (sq_nonneg _)) (norm_nonneg _)

theorem exists_limit (c : S.Consistent (regularized γ ε χ n)) (t : ℝ) :
    ∃ q : PDF (Config n), Scheme.Limit a h t q := by
  obtain ⟨u,m,_,b,l⟩ := PDF.weak_bounded (fun j => a.evolve h j t) a.pos.le
    (fun j => ae_of_all _ (a.cap h j t))
  have i := mass_at_most_one _ m b l
  obtain ⟨C,B⟩ := (laplacian_compact (shellCut_support (n := n) 0)).exists_bound_of_continuous
    (laplacian_cont (shellCut_smooth 0))
  have e (k : ℕ) :
      ‖(∫ x, cutoff k x * u x) - ∫ x, cutoff k x * P x‖ ≤
        ‖ε‖ * (radius k ^ 2 * C) * ‖t‖ := by
    have d := (cutoff_smooth (n := n) k).continuous
    have z := tendsto_nhds_unique (l _ (d.memLp_of_hasCompactSupport (cutoff_compact k)))
      (a.forward S h t (d.integrable_of_hasCompactSupport (cutoff_compact k)))
    simp_rw [mul_comm (cutoff k _)]
    rw [z, ← P.expect]
    exact cutoff_bound a h c B k t
  have r : Tendsto (fun k => ‖ε‖ * (radius k ^ 2 * C) * ‖t‖) atTop (𝓝 0) := by
    simpa using (((radius_lim.pow 2).mul_const C).const_mul ‖ε‖).mul_const ‖t‖
  have y := le_of_tendsto_of_tendsto' ((mass_cutoff i).sub (mass_cutoff P.int)).norm r e
  rw [norm_le_zero_iff,sub_eq_zero,P.mass] at y
  let q : PDF (Config n) := ⟨u,m,fun x => (b x).1,i,y⟩
  exact ⟨q,fun x => (b x).2,l,(shells n).test_lim (F := q) l⟩

/-- Construction for a fixed positive viscosity and arbitrary bounded initial density. -/
theorem solution_profile (p : 0 < ε) (cut : Profile χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (hp : 0 < M) (cap : ∀ᵐ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n), (∀ t x, F t x ≤ M) ∧
      ∀ T : ℝ, 0 < T → IntegratedWeak (regularized γ ε χ n) T P F := by
  obtain ⟨s⟩ := Scheme.Start.exists_of_cap hp cap
  have c := consistent_profile γ p cut n lo hi
  choose F l using exists_limit s (reversible_profile γ p cut n) c
  exact ⟨F,fun t => (l t).cap,fun T hT =>
    (integrated_iff hT (fun φ d k => (c φ d k).int')).mpr (c.weak l)⟩

theorem solution (p : 0 < ε) (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (hp : 0 < M) (cap : ∀ᵐ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n), (∀ t x, F t x ≤ M) ∧
      ∀ T : ℝ, 0 < T → IntegratedWeak (regularized γ ε χ n) T P F :=
  solution_profile p (cut : Profile χ) lo hi hp cap

end KacLandau.Barrier.ViscousWalk
end

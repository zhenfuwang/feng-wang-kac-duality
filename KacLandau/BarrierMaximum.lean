import KacLandau.BarrierSpatial

/-!
# Appendix A. Maximum principle on the unbounded configuration space

The barrier is σ F(t,x) − δ E(x) − δ (6nε + 1)t. The strictly positive
surplus 1 works also for zero viscosity. Only a past time derivative
estimate is needed, so the maximum may occur at the final time.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t σ B : ℝ} {χ : ℝ → ℝ} {F : ℝ → Config n → ℝ}

/-- Bounded classical solutions on one finite time interval. No bounds
on spatial derivatives at infinity are required for comparison. -/
structure ClassicalSolution (γ ε : ℝ) (χ : ℝ → ℝ) (T : ℝ)
    (F : ℝ → Config n → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × Config n => F p.1 p.2) (Icc 0 T ×ˢ univ)
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |F t x| ≤ M
  smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (F t)
  equation : ∀ t ∈ Ioc 0 T, ∀ x,
    HasDerivAt (fun s => F s x) (regularized γ ε χ n (F t) x) t

theorem past_slope {g : ℝ → ℝ} {r c : ℝ} (ht : 0 < t) (d : HasDerivAt g r t)
    (h : ∀ s ∈ Icc 0 t, σ * g s - c * s ≤ σ * g t - c * t) : c ≤ σ * r := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp d).1.const_mul σ) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with s hs h0
  have hst : s < t := hs
  rw [slope_def_field,← mul_div_assoc,le_div_iff_of_neg (sub_neg.mpr hst)]
  linarith [h s ⟨le_of_lt h0,hst.le⟩]

/-- Bound the penalized solution on the entire strip using a compact
cylinder. The radius of this cylinder is allowed to depend on δ. -/
theorem ClassicalSolution.barrier (a : ClassicalSolution γ ε χ T F)
    (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r) (init : ∀ x, σ * F 0 x ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc 0 T) (x : Config n) :
    σ * F t x - δ * energy x - (6 * n * ε + 1) * δ * t ≤ B := by
  let c := (6 * n * ε + 1) * δ
  have hc : 0 ≤ c := by unfold c; positivity
  let G (p : ℝ × Config n) := σ * F p.1 p.2 - δ * energy p.2 - c * p.1
  obtain ⟨M,hM⟩ := a.bounded
  let R := (|σ| * M - B) / δ
  have outside (s : ℝ) (hs : s ∈ Icc 0 T) (y : Config n) (hy : y ∉ shell n R) :
      G (s,y) ≤ B := by
    have e := (div_lt_iff₀ hδ).mp (show R < energy y from not_le.mp hy)
    have k : σ * F s y ≤ |σ| * M :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hM s hs y) (abs_nonneg _)))
    change σ * F s y - δ * energy y - c * s ≤ B
    linarith [mul_nonneg hc hs.1]
  by_contra! bad
  change B < G (t,x) at bad
  have hx : x ∈ shell n R := by
    by_contra h
    exact bad.not_ge (outside t ht x h)
  have ct : ContinuousOn G (Icc 0 T ×ˢ shell n R) :=
    (((a.cont.mono (fun _ hp => ⟨hp.1,mem_univ _⟩)).const_mul σ).sub
      ((energy_cont.comp continuous_snd).continuousOn.const_mul δ)).sub
      (continuous_fst.continuousOn.const_mul c)
  obtain ⟨⟨s,y⟩,⟨hs,_⟩,maximal⟩ :=
    (isCompact_Icc.prod (shell_compact n R)).exists_isMaxOn ⟨(t,x),ht,hx⟩ ct
  have mx : B < G (s,y) := bad.trans_le (maximal (show (t,x) ∈ _ from ⟨ht,hx⟩))
  have global (u : ℝ) (hu : u ∈ Icc 0 T) (z : Config n) : G (u,z) ≤ G (s,y) := by
    by_cases hz : z ∈ shell n R
    · exact maximal (show (u,z) ∈ _ from ⟨hu,hz⟩)
    exact (outside u hu z hz).trans mx.le
  have pos : 0 < s := by
    rcases (show 0 ≤ s from hs.1).eq_or_lt with e|e
    · subst s
      change B < σ * F 0 y - δ * energy y - c * 0 at mx
      linarith [init y,mul_nonneg hδ.le (energy_nn y)]
    exact e
  have hst : s ∈ Ioc 0 T := ⟨pos,hs.2⟩
  have space : σ * regularized γ ε χ n (F s) y ≤ 6 * n * ε * δ := by
    apply regularized_le γ hε hχ (a.smooth s hst)
    intro z
    exact (sub_le_sub_iff_right (c * s)).mp (global s hs z)
  have time : c ≤ σ * regularized γ ε χ n (F s) y := by
    apply past_slope pos (a.equation s hst y)
    intro u hu
    have e := global u ⟨hu.1,hu.2.trans hs.2⟩ y
    change σ * F u y - δ * energy y - c * u ≤ σ * F s y - δ * energy y - c * s at e
    linarith
  unfold c at time
  linarith

theorem ClassicalSolution.signed_le (a : ClassicalSolution γ ε χ T F)
    (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r) (init : ∀ x, σ * F 0 x ≤ B)
    (ht : t ∈ Icc 0 T) (x : Config n) : σ * F t x ≤ B := by
  let g (δ : ℝ) := σ * F t x - δ * energy x - (6 * n * ε + 1) * δ * t
  have c : Continuous g := by unfold g; fun_prop
  have z : g 0 ≤ B := by
    apply le_of_tendsto (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact a.barrier hε hχ init hδ ht x
  simpa [g] using z

theorem ClassicalSolution.nonneg (a : ClassicalSolution γ ε χ T F)
    (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r) (init : ∀ x, 0 ≤ F 0 x)
    (ht : t ∈ Icc 0 T) (x : Config n) : 0 ≤ F t x := by
  simpa using a.signed_le (σ := -1) (B := 0) hε hχ (by simpa using init) ht x

/-- The pointwise form of the Appendix A maximum principle. -/
theorem maximum_principle (a : ClassicalSolution γ ε χ T F)
    (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r) (init : ∀ x, |F 0 x| ≤ B)
    (ht : t ∈ Icc 0 T) (x : Config n) : |F t x| ≤ B := by
  apply abs_le.mpr
  constructor
  · have k := a.signed_le (σ := -1) (B := B) hε hχ
      (fun y => by simpa only [neg_one_mul] using (neg_le_abs (F 0 y)).trans (init y)) ht x
    linarith
  simpa using a.signed_le (σ := 1) (B := B) hε hχ
    (fun y => by simpa using (le_abs_self _).trans (init y)) ht x

end KacLandau.Barrier
end

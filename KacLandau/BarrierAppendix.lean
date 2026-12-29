import KacLandau.BarrierFlux
import KacLandau.Moment

/-!
# Appendix A. A priori estimates for bounded classical solutions

Initial integrability alone is enough. Boundedness first gives a local
mass estimate growing as the dimension power of the radius. The weak
equation improves this bound successively until it is independent of
the radius. Fatou's lemma then gives integrability at each positive
time. Taking the radius to infinity in the flux estimate gives exact
conservation of mass.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t B : ℝ} {χ : ℝ → ℝ} {F : ℝ → Config n → ℝ}

theorem local_mass_bound (a : ClassicalSolution γ ε χ T F) (w : WeakEquation γ ε χ T F)
    (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x) (i : Integrable (F 0)) (h : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m s, s ∈ Icc 0 T → localMass F m s ≤ K := by
  let P (d : ℕ) := ∃ K : ℝ, 0 ≤ K ∧ ∀ m s, s ∈ Icc 0 T →
    localMass F m s ≤ K * (m+1:ℝ)^d
  have descend (d : ℕ) (b : P d) : P 0 := by
    induction d with
    | zero => exact b
    | succ d ih => exact ih (remove_power a w p i h d b)
  suffices r : P (Module.finrank ℝ (Config n)) by
    simpa [P] using descend _ r
  obtain ⟨M,k⟩ := a.bounded
  have j := (abs_nonneg _).trans (k 0 (left_mem_Icc.mpr h) 0)
  have u : 0 ≤ ∫ x : Config n, shellCut 0 x := integral_nonneg (shellCut_nn 0)
  refine ⟨M * (∫ x : Config n, shellCut 0 x),mul_nonneg j u,fun m s hs => ?_⟩
  have integr : Integrable (cutoff m : Config n → ℝ) :=
    (cutoff_smooth m).continuous.integrable_of_hasCompactSupport (cutoff_compact m)
  refine (integral_mono (local_integrable a hs m) (integr.mul_const M)
    (fun x => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (k s hs x))
      (show 0 ≤ cutoff m x from shellCut_nn _ _))).trans_eq ?_
  rw [integral_mul_const]
  simp only [cutoff,radius,one_div]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (by positivity : 0 ≤ (m:ℝ) + 1),
    smul_eq_mul]
  ring

theorem ClassicalSolution.mass (a : ClassicalSolution γ ε χ T F) (w : WeakEquation γ ε χ T F)
    (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x) (i : Integrable (F 0)) (ht : t ∈ Icc 0 T) :
    Integrable (F t) ∧ (∫ x, F t x) = ∫ x, F 0 x := by
  obtain ⟨K,k,h⟩ := local_mass_bound a w p i (ht.1.trans ht.2)
  have b (x : Config n) : Tendsto (fun m => cutoff m x * F t x) atTop (𝓝 (F t x)) := by
    have q := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
      (radius_lim.smul_const x)
    have z : shellCut 0 (0 : Config n) = 1 :=
      (shellBump 0).one_of_mem_closedBall (by simp [energy,total,kinetic,shellBump])
    simpa only [cutoff,Function.comp_def,zero_smul,z,one_mul] using q.mul_const (F t x)
  have e := integral_limit_bound (u := fun m x => cutoff m x * F t x)
    (ae_of_all _ b) (local_integrable a ht)
    (fun m => ae_of_all _ fun x => mul_nonneg (shellCut_nn _ _) (p t ht x)) (fun m => h m t ht)
  refine ⟨e.1,?_⟩
  obtain ⟨A,a₀,j⟩ := cutoff_le γ ε χ n
  have r := ((mass_cutoff e.1).sub (mass_cutoff i)).norm
  have z := ((((radius_lim.pow 2).const_mul A).mul_const K).mul_const T)
  have g := le_of_tendsto_of_tendsto' r z (fun m => flux a w p j a₀ m (h _) k ht)
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,norm_le_zero_iff,
    sub_eq_zero] using g

/-- Proposition A.1. Pointwise maximum principle, positivity and preservation
of the L¹ norm. Only the initial slice is assumed integrable. -/
theorem proposition_A_1 (a : ClassicalSolution γ ε χ T F)
    (hε : 0 < ε) (hχ : ∀ r, 0 ≤ χ r) (χc : Continuous χ)
    (χz : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (c : ContinuousOn (fun p : ℝ × Config n => regularized γ ε χ n (F p.1) p.2)
      (Icc 0 T ×ˢ univ))
    (i : Integrable (F 0)) (init : ∀ x, F 0 x ∈ Icc 0 B) (ht : t ∈ Icc 0 T) :
    (∀ x, F t x ∈ Icc 0 B) ∧ Integrable (F t) ∧ (∫ x, |F t x|) = ∫ x, |F 0 x| := by
  have f (s : ℝ) (hs : s ∈ Icc 0 T) := a.nonneg hε.le hχ (fun y => (init y).1) hs
  obtain ⟨m,e⟩ := a.mass (a.weak (rate_cont γ hε χc χz) c) f i ht
  refine ⟨fun x => ⟨f t ht x,?_⟩,m,?_⟩
  · simpa using a.signed_le (σ := 1) (B := B) hε.le hχ
      (fun y => by simpa using (init y).2) ht x
  simpa only [abs_of_nonneg (f _ ht _),abs_of_nonneg (init _).1] using e

end KacLandau.Barrier
end

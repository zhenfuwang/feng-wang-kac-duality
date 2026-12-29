import KacLandau.Space

/-!
# The four modes of convergence

All limits are taken at a fixed time. The ordinary weak convergence statement
uses exactly the tensor test of the paper. The estimate proving it allows
arbitrary bounded joint tests.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ContDiff
namespace KacLandau

variable {k : ℕ} {P : ∀ n, PDF (Config n)} {f : PDF Velocity}

def WeakChaos (P : ∀ n, PDF (Config n)) (f : PDF Velocity) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ φ : Velocity → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ x : Config k,
      ((P n).marginal f k x - f.tensor k x) * ∏ i, φ (x i)) atTop (𝓝 0)

def WassersteinChaos (P : ∀ n, PDF (Config n)) (f : PDF Velocity) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun n => wasserstein₂ ((P n).marginal f k) (f.tensor k)) atTop (𝓝 0)

def EntropicChaos (P : ∀ n, PDF (Config n)) (f : PDF Velocity) : Prop :=
  Tendsto (fun n => (P n).entropy / n) atTop (𝓝 f.entropy)

def StrongChaos (P : ∀ n, PDF (Config n)) (f : PDF Velocity) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun n => ∫ x, |(P n).marginal f k x - f.tensor k x|) atTop (𝓝 0)

structure Chaos (P : ∀ n, PDF (Config n)) (f : PDF Velocity) : Prop where
  weak : WeakChaos P f
  wasserstein : WassersteinChaos P f
  entropy : EntropicChaos P f
  strong : StrongChaos P f

theorem StrongChaos.test (s : StrongChaos P f) (hk : 1 ≤ k) {g : Config k → ℝ}
    {C : ℝ} (hc : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, ((P n).marginal f k x - f.tensor k x) * g x) atTop (𝓝 0) := by
  have l := (s k hk).mul_const C
  rw [zero_mul] at l
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun n => abs_nonneg _) ?_ l
  intro n
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((((P n).marginal f k).int.sub' (f.tensor k).int).abs.mul_const C) ?_
  exact ae_of_all _ fun x => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _))

theorem StrongChaos.weak (s : StrongChaos P f) : WeakChaos P f := by
  intro k hk φ hφ h
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuous hφ.continuous
  apply s.test hk (C := ∏ _i : Fin k, C)
  intro x
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (Real.norm_eq_abs _).symm.le.trans
    (hC (x i)))

theorem StrongChaos.wasserstein (s : StrongChaos P f) (q : NormalEnergy f)
    (p : ∀ n, NormalSystem (P n)) : WassersteinChaos P f := by
  intro k hk
  apply PDF.transport_lim (W := energy) (by fun_prop)
    (fun z => sum_nonneg fun i _ => sq_nonneg _) (fun x => by simp)
    sqCost_le energy_nn (q.tensor k).energy_int _ (s k hk)
  filter_upwards [eventually_ge_atTop k] with n hn
  have e := (p n).first f hn
  exact ⟨e.energy_int,e.energy_eq.trans (q.tensor k).energy_eq.symm⟩

theorem chaos_of_contiguous (h : Contiguous (fun n => (P n).prob) f.prob)
    (q : NormalEnergy f) (p : ∀ n, NormalSystem (P n))
    (symm : ∀ n, Exchangeable (P n).prob)
    {M : ℝ} (hm : 1 ≤ M) (hf : ∀ᵐ x, f x ≤ M) (hp : ∀ n, ∀ᵐ x, P n x ≤ M^n) :
    Chaos P f := by
  have s : StrongChaos P f := fun _ hk => PDF.strong_chaos h symm hk
  refine ⟨s.weak,s.wasserstein q p,?_,s⟩
  exact PDF.entropic_chaos h (q.log_int hm hf) kinetic_nn gaussian_int hm
    (by norm_num : (0:ℝ) ≤ 3) hp (fun n => (p n).energy_int) (fun n => (p n).energy_eq.le)

end KacLandau
end

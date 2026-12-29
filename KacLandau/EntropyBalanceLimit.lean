import KacLandau.EntropyBalanceLocal

/-!
# Removal of the compact entropy tests

The absolute entropy is bounded using the Gaussian reference density and
the exact energy law. The angular part of each test vanishes and the heat
remainder tends to zero. Fatou then supplies integrability of the full
dissipation, enabling dominated convergence for the equality.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}

theorem density_bound (Q : PDF (Config n)) {M : ℝ} (hm : 1 ≤ M) (b : ∀ x, Q x ≤ M)
    (j : Integrable (fun x => energy x * Q x)) :
    Integrable (density Q.val) ∧
    (∫ x, ‖density Q.val x‖) ≤ log M + (∫ x, energy x * Q x) + ∫ x : Config n, exp (-energy x) := by
  have v := ((Q.int.mul_const (log M)).add j).add (energy_gaussian n)
  have p (x : Config n) : ‖density Q.val x‖ ≤
      Q x * log M + energy x * Q x + exp (-energy x) := by
    have z := Q.nonneg x
    have e := energy_nn x
    have h := log_weight_le (Q x) (exp (-energy x)) z (exp_pos _)
    rw [log_exp] at h
    rw [Real.norm_eq_abs,density,abs_le]
    refine ⟨by linarith [mul_nonneg z (log_nonneg hm)],?_⟩
    rcases z.eq_or_lt with l|l
    · simp [← l,(exp_pos _).le]
    linarith [mul_nonneg e z,exp_pos (-energy x),mul_le_mul_of_nonneg_left (log_le_log l (b x)) z]
  have i : Integrable (density Q.val) :=
    v.mono' (Q.meas.mul Q.meas.log).aestronglyMeasurable (ae_of_all _ p)
  refine ⟨i,(integral_mono i.norm v p).trans_eq ?_⟩
  rw [integral_add' ((Q.int.mul_const (log M)).add j) (energy_gaussian n),
    integral_add' (Q.int.mul_const (log M)) j,integral_mul_const,Q.mass,one_mul]

theorem cutoff_limit (x : Config n) (u : ℝ) :
    Tendsto (fun m => cutoff m x * u) atTop (𝓝 u) := by
  have q := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
    (radius_lim.smul_const x)
  have z : shellCut 0 (0 : Config n) = 1 :=
    (shellBump 0).one_of_mem_closedBall (by simp [energy,KacLandau.total,kinetic,shellBump])
  simpa only [cutoff,Function.comp_def,zero_smul,z,one_mul] using q.mul_const u

namespace Flow
variable (a : Flow γ ε χ T F)
include a

theorem uniform_density :
    ∃ K : ℝ, ∀ s ∈ Icc 0 T, Integrable (density (F s).val) ∧
      (∫ x, ‖density (F s).val x‖) ≤ K := by
  obtain ⟨B,r⟩ := a.pde.bounded
  have he := a.heat_pos
  have j : Integrable (fun x => energy x * F 0 x) := by
    simpa only [mul_comm (energy _)] using (F 0).expect_int.mp a.moment
  refine ⟨log (max 1 B) + ((∫ x, energy x * F 0 x) + 6 * n * ε * T) +
      ∫ x : Config n, exp (-energy x),fun s hs => ?_⟩
  obtain ⟨i,z⟩ := a.pde.energy_identity
    (a.pde.weak (rate_cont γ a.heat_pos a.cut.cont a.cut.near) a.rhs)
    (fun s _ x => (F s).nonneg x) (F 0).int j hs
  obtain ⟨k,q⟩ := density_bound (F s) (le_max_left 1 B)
    (fun x => ((le_abs_self _).trans (r s hs x)).trans (le_max_right _ _)) i
  refine ⟨k,q.trans ?_⟩
  rw [z,(F 0).mass,mul_one]
  gcongr
  exact hs.2

theorem boundary_limit (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => ∫ s in Ioc 0 t, ∫ x,
      regularized γ ε χ n (cutoff m) x * density (F s).val x) atTop (𝓝 0) := by
  obtain ⟨K,b⟩ := a.uniform_density
  obtain ⟨C,c⟩ := (laplacian_compact (shellCut_support (n := n) 0)).exists_bound_of_continuous
    (laplacian_cont (shellCut_smooth 0))
  have u : 0 ≤ C := (norm_nonneg _).trans (c 0)
  let B (m : ℕ) := ‖ε‖ * (radius m ^ 2 * C)
  have r : Tendsto (fun m => B m * K * volume.real (Ioc 0 t)) atTop (𝓝 0) := by
    simpa [B] using ((((radius_lim.pow 2).mul_const C).const_mul ‖ε‖).mul_const K).mul_const
      (volume.real (Ioc 0 t))
  refine squeeze_zero_norm (fun m => ?_) r
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro s hs
  obtain ⟨i,l⟩ := b s ⟨hs.1.le,hs.2.trans ht.2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (show 0 ≤ B m by unfold B; positivity))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (i.norm.const_mul _)
  refine ae_of_all _ fun x => ?_
  rw [norm_mul,regularized_cutoff,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c _) (sq_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

theorem integrated (ht : t ∈ Icc 0 T) :
    Integrable (fun z => loss γ ε χ (F z.1).val z.2) (cylinder n t) ∧
    (∫ z, loss γ ε χ (F z.1).val z.2 ∂cylinder n t) = (F 0).entropy - (F t).entropy := by
  obtain ⟨_,b⟩ := a.uniform_density
  let L (z : ℝ × Config n) := loss γ ε χ (F z.1).val z.2
  let D (m : ℕ) (z : ℝ × Config n) := cutoff m z.2 * L z
  have k : Tendsto (fun m => ∫ z, D m z ∂cylinder n t) atTop
      (𝓝 ((F 0).entropy - (F t).entropy)) := by
    have v := (a.boundary_limit ht).sub ((mass_cutoff (b t ht).1).sub
      (mass_cutoff (b 0 (left_mem_Icc.mpr (ht.1.trans ht.2))).1))
    rw [zero_sub,neg_sub] at v
    exact v.congr (fun m => (a.localized ht m).2.symm)
  obtain ⟨C,c⟩ := k.bddAbove_range
  have p : ∀ᵐ z ∂cylinder n t, Tendsto (fun m => D m z) atTop (𝓝 (L z)) :=
    ae_of_all _ fun z => cutoff_limit _ _
  have j (m) : Integrable (D m) (cylinder n t) := (a.localized ht m).1
  have i : Integrable L (cylinder n t) :=
    (integral_limit_bound p j (fun m => ae_of_all _ fun z => mul_nonneg
      (show 0 ≤ cutoff m z.2 from shellCut_nn _ _)
      (loss_nn a.cut γ a.heat_pos ((F z.1).nonneg z.2))) (C := C)
      (fun m => c (mem_range_self m))).1
  refine ⟨i,tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (fun m => (j m).1) i.norm (fun m => ae_of_all _ fun z => ?_) p) k⟩
  change ‖cutoff m z.2 * L z‖ ≤ ‖L z‖; rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cutoff m z.2 from shellCut_nn _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (shellCut_le _ _)

end Flow
end KacLandau.Barrier.Entropy
end

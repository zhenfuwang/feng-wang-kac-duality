import KacLandau.JointFullDuhamel

/-! # Space-time Fisher integrability from the localized entropy balance -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

namespace Trajectory
open Real
variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}
variable (a : Trajectory γ ε χ T F)
include a

theorem uniform_density :
    ∃ K : ℝ, ∀ s ∈ Icc 0 T, Integrable (Entropy.density (F s).val) ∧
      (∫ x, ‖Entropy.density (F s).val x‖) ≤ K := by
  obtain ⟨B,r⟩ := a.pde.bounded
  have he := a.heat_pos
  have j : Integrable (fun x => energy x * F 0 x) := by
    simpa only [mul_comm (energy _)] using (F 0).expect_int.mp a.moment
  refine ⟨log (max 1 B) + ((∫ x, energy x * F 0 x) + 6 * n * ε * T) +
      ∫ x : Config n, exp (-energy x),fun s hs => ?_⟩
  obtain ⟨i,z⟩ := a.pde.energy_identity
    (a.pde.weak a.rates a.rhs)
    (fun s _ x => (F s).nonneg x) (F 0).int j hs
  obtain ⟨k,q⟩ := density_bound (F s) (le_max_left 1 B)
    (fun x => ((le_abs_self _).trans (r s hs x)).trans (le_max_right _ _)) i
  refine ⟨k,q.trans ?_⟩
  rw [z,(F 0).mass,mul_one]
  gcongr
  exact hs.2

theorem boundary_limit (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => ∫ s in Ioc 0 t, ∫ x,
      regularized γ ε χ n (cutoff m) x * Entropy.density (F s).val x) atTop (𝓝 0) := by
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

theorem entropy_bound (ht : t ∈ Ioc 0 T) (m : ℕ) :
    (∫ x, cutoff m x * entropyRate γ ε χ (F t).val x) ≤
      (∫ x, regularized γ ε χ n (cutoff m) x * Entropy.density (F t).val x)
      - ε * ∫ x, cutoff m x * density (F t) x := by
  have u := Ioc_subset_Icc_self ht
  have d := a.smooth t u
  have p := a.pos t u
  have e : ContDiff ℝ 3 (Entropy.density (F t).val) := d.mul (log_diff d p)
  have i (g : Config n → ℝ) (c : Continuous g) : Integrable (fun x => cutoff m x * g x) :=
    ((cutoff_smooth m).continuous.mul c).integrable_of_hasCompactSupport
      (cutoff_compact m).mul_right
  rw [← regularized_symmetry a.rates (cutoff_smooth m) (e.of_le (by decide))
    (cutoff_compact m),le_sub_iff_add_le,← integral_const_mul,
    ← integral_add (i _ (slice a.rate_continuous u)) ((i _ (slice a.fisher_cont u)).const_mul ε)]
  refine integral_mono ((i _ (slice a.rate_continuous u)).add
    ((i _ (slice a.fisher_cont u)).const_mul ε)) (i _ (reg_diff a.freq e).continuous) ?_
  intro x
  simp only [regularized_density γ ε χ (a.pde.smooth t ht) p,
    entropyRate,mul_add,mul_left_comm ε (cutoff _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.heat_le_loss t x) (shellCut_nn _ _))

omit a in
theorem boundary_cont {u : ℝ × Config n → ℝ} (h : ContinuousOn u (Icc 0 T ×ˢ univ)) (m : ℕ) :
    ContinuousOn (fun s => ∫ x, regularized γ ε χ n (cutoff m) x * u (s,x)) (Icc 0 T) := by
  rw [cutoff_generator]
  exact Q_cont h ((laplacian_cont (cutoff_smooth m)).const_mul ε)
    (laplacian_compact (cutoff_compact m)).mul_left

theorem localized_heat (ht : t ∈ Icc 0 T) (m : ℕ) :
    ε * (∫ z, cutoff m z.2 * density (F z.1) z.2 ∂cylinder n t) ≤
      (∫ s in Ioc 0 t, ∫ x, regularized γ ε χ n (cutoff m) x * Entropy.density (F s).val x) -
      ((∫ x, cutoff m x * Entropy.density (F t).val x) -
      (∫ x, cutoff m x * Entropy.density (F 0).val x)) := by
  have j := Q_cont a.fisher_cont (cutoff_smooth m).continuous (cutoff_compact m)
  have b := boundary_cont (γ := γ) (ε := ε) (χ := χ) a.entropy_cont m
  have d := duhamel a.entropy_cont (a.rate_continuous.mono
    (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _)))
    (fun s hs x => entropy_deriv (a.pde.equation s hs x) (a.pos s (Ioc_subset_Icc_self hs) x))
    (cutoff_smooth m).continuous (cutoff_compact m) (b.sub (j.const_mul ε))
    (fun s hs => a.entropy_bound hs m) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have k : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [integral_sub' ((b.integrableOn_Icc (μ := volume)).mono_set k)
    ((j.const_mul ε).integrableOn_Icc.mono_set k),integral_const_mul] at d
  rw [Entropy.cylinder,integral_prod _ (compact_int ht a.fisher_cont (cutoff_smooth m).continuous
    (cutoff_compact m))]
  exact le_sub_comm.mp d

set_option maxHeartbeats 600000 in
theorem spacetime (ht : t ∈ Icc 0 T) :
    Integrable (fun z => density (F z.1) z.2) (cylinder n t) := by
  obtain ⟨_,b⟩ := a.uniform_density
  have v := (a.boundary_limit ht).sub ((mass_cutoff (b t ht).1).sub
    (mass_cutoff (b 0 (left_mem_Icc.mpr (ht.1.trans ht.2))).1))
  obtain ⟨C,c⟩ := v.bddAbove_range
  refine (integral_limit_bound (C := C / ε) (μ := cylinder n t)
    (g := fun z => density (F z.1) z.2)
    (u := fun m z => cutoff m z.2 * density (F z.1) z.2)
    (ae_of_all _ fun z => cutoff_limit _ _)
    (fun m => compact_int ht a.fisher_cont (cutoff_smooth m).continuous (cutoff_compact m))
    (fun m => ae_of_all _ fun z => mul_nonneg (shellCut_nn _ _) (density_nn _ _))
    (fun m => (le_div_iff₀' a.heat_pos).mpr ((a.localized_heat ht m).trans
      (c (mem_range_self m))))).1

end Trajectory
end KacLandau.JointFisher.Angular.Full
end

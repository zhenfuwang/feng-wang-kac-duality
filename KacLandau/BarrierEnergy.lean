import KacLandau.BarrierEnergyTest

/-!
# Energy of the regularized master equation

The artificial Laplacian adds 6nε times the mass to the derivative of
the kinetic energy. The angular part preserves energy exactly.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → Config n → ℝ}

theorem pairing_limit (a : ClassicalSolution γ ε χ T F) (w : WeakEquation γ ε χ T F)
    (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x) (i : Integrable (F 0)) (ht : t ∈ Icc 0 T)
    {g : Config n → ℝ} (d : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun m => ∫ s in Ioc 0 t, ∫ x, g (radius m • x) * F s x) atTop
      (𝓝 (t * (g 0 * ∫ x, F 0 x))) := by
  obtain ⟨A,b⟩ := k.exists_bound_of_continuous d
  have h (s : ℝ) (hs : s ∈ Ioc 0 t) : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  let G (m : ℕ) (q : ℝ × Config n) := g (radius m • q.2) * F q.1 q.2
  have c (m : ℕ) : AEStronglyMeasurable (G m) ((volume.restrict (Ioc 0 t)).prod volume) := by
    have e : ContinuousOn (G m) (Ioc 0 t ×ˢ (univ : Set (Config n))) :=
      (d.comp (show Continuous (fun q : ℝ × Config n => radius m • q.2) by fun_prop)).continuousOn.mul
        (a.cont.mono (fun q hq => ⟨h _ hq.1,mem_univ _⟩))
    have j := e.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict,Measure.restrict_univ] at j
  have f (s : ℝ) (hs : s ∈ Icc 0 T) (m : ℕ) (x : Config n) :
      ‖g (radius m • x) * F s x‖ ≤ A * F s x := by
    rw [norm_mul,Real.norm_of_nonneg (p s hs x)]
    exact mul_le_mul_of_nonneg_right (b _) (p s hs x)
  have e : t * (g 0 * ∫ x, F 0 x) = ∫ _s in Ioc 0 t, g 0 * ∫ x, F 0 x := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul]
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => A * ∫ x, F 0 x)
    (fun m => (c m).integral_prod_right') (integrableOn_const measure_Ioc_lt_top.ne)
    (fun m => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨j,y⟩ := a.mass w p i (h _ hs)
    rw [← y,← integral_const_mul]
    exact norm_integral_le_of_norm_le (j.const_mul _) (ae_of_all _ (f _ (h _ hs) m))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨j,y⟩ := a.mass w p i (h _ hs)
  rw [← y,← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => (d.comp (show Continuous (fun x : Config n => radius m • x)
      by fun_prop)).aestronglyMeasurable.mul j.1) (j.const_mul A)
    (fun m => ae_of_all _ (f _ (h _ hs) m)) (ae_of_all _ fun x => ?_)
  simpa only [Function.comp_def,zero_smul] using
    (d.continuousAt.tendsto.comp (radius_lim.smul_const x)).mul_const (F s x)

/-- Exact energy identity. The only moment assumption concerns the initial
condition. The regularized solution need not have unit mass. -/
theorem ClassicalSolution.energy_identity (a : ClassicalSolution γ ε χ T F)
    (w : WeakEquation γ ε χ T F) (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x)
    (i : Integrable (F 0)) (j : Integrable (fun x => energy x * F 0 x)) (ht : t ∈ Icc 0 T) :
    Integrable (fun x => energy x * F t x) ∧
    (∫ x, energy x * F t x) = (∫ x, energy x * F 0 x) + 6 * n * ε * t * ∫ x, F 0 x := by
  let u (m : ℕ) (x : Config n) := cutoff m x * (energy x * F t x)
  have r := pairing_limit a w p i ht
    ((laplacian_cont (n := n) profile_smooth).const_mul ε)
    (show HasCompactSupport (fun x : Config n => ε * laplacian profile x) from
      (laplacian_compact profile_compact).mul_left)
  rw [profile_value] at r
  have q : Tendsto (fun m => ∫ x, u m x) atTop
      (𝓝 ((∫ x, energy x * F 0 x) + 6 * n * ε * t * ∫ x, F 0 x)) := by
    convert (mass_cutoff j).add r using 2
    · rename_i m
      have y := w _ (energyTest_smooth m) (energyTest_compact m) _ ht
      simp only [energyTest_generator] at y
      simp only [energyTest,mul_assoc] at y
      simpa only [u,mul_assoc] using (sub_eq_iff_eq_add'.mp y)
    ring
  obtain ⟨A,b⟩ := q.bddAbove_range
  have f : Continuous (F t) := a.cont.comp_continuous
    (f := fun x => (t,x)) (by fun_prop) (fun x => ⟨ht,mem_univ _⟩)
  have z (m : ℕ) : Integrable (u m) :=
    ((cutoff_smooth m).continuous.mul (energy_cont.mul f)).integrable_of_hasCompactSupport
      (cutoff_compact m).mul_right
  have e : Integrable (fun x => energy x * F t x) := by
    refine (integral_limit_bound (u := u) (C := A) (ae_of_all _ fun x => ?_) z
      (fun m => ae_of_all _ fun x => mul_nonneg (shellCut_nn _ _)
        (mul_nonneg (energy_nn _) (p _ ht x))) (fun m => b (mem_range_self m))).1
    have l := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
      (radius_lim.smul_const x)
    have v : shellCut 0 (0 : Config n) = 1 :=
      (shellBump 0).one_of_mem_closedBall (by simp [energy,total,kinetic,shellBump])
    simpa only [u,cutoff,Function.comp_def,zero_smul,v,one_mul] using l.mul_const (energy x * F t x)
  exact ⟨e,tendsto_nhds_unique (mass_cutoff e) q⟩

end KacLandau.Barrier
end

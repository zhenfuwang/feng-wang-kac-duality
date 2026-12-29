import KacLandau.BarrierEntropyCartesian

/-! # Energy convergence needed for lower semicontinuity of entropy -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ T t : ℝ} {χ : ℝ → ℝ} {P : PDF (Config n)}
  {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem energy_test_limit {Q : PDF (Config n)} (h : Integrable energy Q.prob) :
    Tendsto (fun m => ∫ x, energyTest m x ∂Q.prob) atTop
      (𝓝 (∫ x, energy x ∂Q.prob)) := by
  have k := Q.expect_int.mp h
  simp only [PDF.expect,energyTest]
  simpa only [mul_left_comm (Q.val _) (cutoff _ _)] using mass_cutoff k

/-- The unregularized integrated equation preserves finite energy without
a uniqueness hypothesis on the law. -/
theorem conserve_energy (a : IntegratedWeak (landauMaster γ n) T P G)
    (h : Integrable energy (G 0).prob) (ht : t ∈ Icc 0 T) :
    Integrable energy (G t).prob ∧ (∫ x, energy x ∂(G t).prob) = ∫ x, energy x ∂(G 0).prob := by
  have e (m : ℕ) : (∫ x, energyTest m x ∂(G t).prob) = ∫ x, energyTest m x ∂(G 0).prob := by
    have z (x : Config n) (l : Label n) : orbit l (energyTest m) x = fun _ => energyTest m x := by
      funext s
      simp only [orbit,energyTest,cutoff_hit,scale_hit_energy]
    rw [(a.equation _ (energyTest_smooth m) (energyTest_compact m)).2 t ht,a.initial,
      ← master_eq _ (energyTest_smooth m)]
    simp [master,angular,z,deriv_const']
  have k := (energy_test_limit h).congr fun m => (e m).symm
  obtain ⟨C,c⟩ := k.bddAbove_range
  have i : Integrable energy (G t).prob := by
    refine (integral_limit_bound (u := energyTest) (μ := (G t).prob) (C := C)
      (ae_of_all _ fun x => ?_) (fun m => (cb_of_compact (energyTest_smooth m)
      (energyTest_compact m)).integrable _) (fun m => ae_of_all _ fun x =>
        mul_nonneg (shellCut_nn _ _) (energy_nn _)) (fun m => c (mem_range_self m))).1
    have l := (shellCut_smooth 0 (n := n)).continuous.continuousAt.tendsto.comp
      (radius_lim.smul_const x)
    have v : shellCut 0 (0 : Config n) = 1 :=
      (shellBump 0).one_of_mem_closedBall (by simp [energy,KacLandau.total,kinetic,shellBump])
    simpa only [energyTest,cutoff,Function.comp_def,zero_smul,v,one_mul] using l.mul_const (energy x)
  exact ⟨i,tendsto_nhds_unique (energy_test_limit i) k⟩

theorem energy_convergence (a : IntegratedWeak (landauMaster γ n) T P G)
    (h : Integrable energy (G 0).prob) (ht : t ∈ Icc 0 T) (cut : Cut χ)
    (b : ∀ m, ClassicalSolution γ (radius m) χ T (fun s => (F m s).val))
    (d : ∀ m, ContinuousOn (fun p : ℝ × Config n =>
      regularized γ (radius m) χ n (F m p.1).val p.2) (Icc 0 T ×ˢ univ))
    (i : ∀ m, Integrable energy (F m 0).prob)
    (e : Tendsto (fun m => ∫ x, energy x ∂(F m 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(G 0).prob))) :
    (∀ m, Integrable energy (F m t).prob) ∧ Integrable energy (G t).prob ∧
    Tendsto (fun m => ∫ x, energy x ∂(F m t).prob) subnet
      (𝓝 (∫ x, energy x ∂(G t).prob)) := by
  have k (m : ℕ) := (b m).energy_identity
    ((b m).weak (rate_cont γ (radius_pos m) cut.cont cut.near) (d m))
    (fun s _ x => (F m s).nonneg x) (F m 0).int
    (by simpa only [mul_comm (energy _)] using (F m 0).expect_int.mp (i m)) ht
  obtain ⟨l,z⟩ := conserve_energy a h ht
  refine ⟨fun m => (F m t).expect_int.mpr ?_,l,?_⟩
  · simpa only [mul_comm (energy _)] using (k m).1
  have r := e.add (((radius_lim.mono_left subnet_le).const_mul (6 * (n:ℝ))).mul_const t)
  rw [mul_zero,zero_mul,add_zero,← z] at r
  refine r.congr fun m => ?_
  simp only [PDF.expect]
  simpa only [mul_comm (energy _),(F m 0).mass,mul_one] using (k m).2.symm

/-- Entropy inequality with energy convergence reduced to the initial data.
The pointwise maximum principle supplies the uniform cap on the approximants. -/
theorem classical_entropy {M : ℝ} (h : Approximation γ χ T (fun m => F m 0) F)
    (a : IntegratedWeak (landauMaster γ n) T P G)
    (cut : Cut χ) (ht : t ∈ Icc 0 T)
    (b : ∀ m, ClassicalSolution γ (radius m) χ T (fun s => (F m s).val))
    (d : ∀ m, ContinuousOn (fun p : ℝ × Config n =>
      regularized γ (radius m) χ n (F m p.1).val p.2) (Icc 0 T ×ˢ univ))
    (hm : 1 ≤ M) (cap : ∀ m x, F m 0 x ≤ M) (q : ∀ x, G t x ≤ M)
    (i : ∀ m, Integrable energy (F m 0).prob) (j : Integrable energy (G 0).prob)
    (e : Tendsto (fun m => ∫ x, energy x ∂(F m 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(G 0).prob)))
    (lim : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    (reg : ∀ m, ∀ s ∈ Ioc 0 T, Regular γ (radius m) χ (F m s))
    (finite : ∀ m, IntegrableOn (fun s => production γ (radius m) χ (F m s)) (Ioc 0 T))
    (balance : Balance γ χ F t)
    (initial : Tendsto (fun m => (F m 0).entropy) subnet (𝓝 (G 0).entropy)) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧ dissipation γ G t ≤ liminf (total γ χ F t) subnet ∧
    (G t).entropy + dissipation γ G t ≤ (G 0).entropy := by
  obtain ⟨ei,ej,y⟩ := energy_convergence a j ht cut b d i e
  refine appendix_entropy h cut ht hm ?_ q ei ej y lim reg finite balance initial
  intro m s hs
  exact ae_of_all _ fun x => by
    simpa only [one_mul] using (b m).signed_le (σ := 1) (B := M)
      (radius_pos _).le (fun r => (cut.unit r).1) (fun z => by simpa using cap m z) hs x

end KacLandau.Barrier.Entropy
end

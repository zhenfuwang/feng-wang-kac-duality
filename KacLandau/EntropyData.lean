import KacLandau.EntropyDataRepresentative

/-!
# Appendix A. Construction with the entropy inequality

Starting from bounded one-particle data with finite kinetic energy, the
weighted Gaussian regularization gives a common sequence for the weak
equation, the exact regularized balance and the limiting entropy inequality.
The only existence input is classical solvability of the smooth strictly
parabolic equations on a slightly larger interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Appendix
open Barrier Barrier.Entropy

variable {n : ℕ} {γ T M : ℝ} {P : PDF Velocity} {Q : ℕ → PDF Velocity}
  {U : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem Prepared.inequality (h : Prepared P M Q) (ip : Integrable kinetic P.prob)
    (m : 0 ≤ M) (e : ∀ j, U j 0 = (Q j).tensor n)
    (u : ∀ j, Flow γ (radius j) cutoffProfile T (U j))
    (v : G 0 = P.tensor n) (b : ∀ s ∈ Ioc 0 T, ∀ x, G s x ≤ (initialCap M)^n)
    (w : IntegratedWeak (landauMaster γ n) T (P.tensor n) G)
    (l : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧
    dissipation γ G t ≤ liminf (Barrier.Entropy.total γ cutoffProfile U t) subnet ∧
    (G t).entropy + dissipation γ G t ≤ (P.tensor n).entropy := by
  rcases ht.1.eq_or_lt with ht0|ht0
  · subst t
    have z : (⋃ k, costs γ G 0 k) = {0} := by
      ext x
      constructor
      · intro hx
        obtain ⟨k,f,_,rfl⟩ := mem_iUnion.mp hx
        simp [action]
      intro hx
      rw [mem_singleton_iff.mp hx]
      exact mem_iUnion.mpr ⟨0,zero_cost⟩
    have y : Barrier.Entropy.total γ cutoffProfile U 0 = fun _ => 0 :=
      funext fun j => by simp [Barrier.Entropy.total]
    simp [dissipation,z,v,y,isLUB_singleton]
  have hm : 1 ≤ (initialCap M)^n :=
    one_le_pow₀ (by unfold initialCap; linarith [Equilibrium.cap_one])
  have q (j x) : U j 0 x ≤ (initialCap M)^n := by rw [e]; exact h.tensor_cap j n x
  have j : Integrable KacLandau.energy (G 0).prob := by rw [v]; exact (product_energy ip n).1
  have y : Tendsto (fun j => ∫ x, KacLandau.energy x ∂(U j 0).prob) subnet
      (𝓝 (∫ x, KacLandau.energy x ∂(G 0).prob)) := by
    simp_rw [e,v]
    exact (h.energy n).mono_left subnet_le
  have r : Tendsto (fun j => (U j 0).entropy) subnet (𝓝 (G 0).entropy) := by
    simp_rw [e,v]
    exact (h.entropy n).mono_left subnet_le
  have z := entropy_inequality u w ht hm q (b _ ⟨ht0,ht.2⟩) j y l r
  rwa [v] at z

/-- A bounded weak solution with finite conserved energy and the entropy
inequality. The approximants converge uniformly in time against every
Lebesgue integrable test. No convergence of initial energies or entropies,
nor any regularized entropy estimate, is assumed. -/
theorem weak_entropy_from_classical (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (ip : Integrable kinetic P.prob)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (Q : ℕ → PDF Velocity) (U : ℕ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      Prepared P M Q ∧ (∀ j, U j 0 = (Q j).tensor n) ∧
      (∀ j, Flow γ (radius j) cutoffProfile T (U j)) ∧
      (∀ t ∈ Icc 0 T, Balance γ cutoffProfile U t) ∧
      G 0 = P.tensor n ∧ (∀ t ∈ Ioc 0 T, ∀ x, G t x ≤ (initialCap M)^n) ∧
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧
      (∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, Integrable energy (G t).prob ∧
        (∫ x, energy x ∂(G t).prob) = n * (∫ x, kinetic x ∂P.prob) ∧
        IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
        0 ≤ dissipation γ G t ∧
        dissipation γ G t ≤ liminf (Barrier.Entropy.total γ cutoffProfile U t) subnet ∧
        (G t).entropy + dissipation γ G t ≤ n * P.entropy := by
  obtain ⟨Q,h⟩ := prepared_data ip m b
  obtain ⟨U,G,e,u,v,c,w,l⟩ := h.bounded_limit m b sol lo hi p
  refine ⟨Q,U,G,h,e,u,fun _ ht => balance_of_flows u ht,v,c,w,l,fun t ht => ?_⟩
  have j : Integrable energy (G 0).prob := by rw [v]; exact (product_energy ip n).1
  obtain ⟨i,z⟩ := conserve_energy w j ht
  rw [v,(product_energy ip n).2] at z
  refine ⟨i,z,?_⟩
  have a := h.inequality ip m e u v c w l ht
  rwa [product_entropy ip (le_max_left 1 M)
    (b.mono fun _ hx => hx.trans (le_max_right _ _)) n] at a

/-- A common absolute entropy and dissipation bound for all viscosities
and all times on the compact interval. The initial energy convergence
controls the moment term in the Gaussian reference inequality. -/
theorem uniform_entropy_bound (h : Prepared P M Q) (m : 0 ≤ M)
    (e : ∀ j, U j 0 = (Q j).tensor n) (u : ∀ j, Flow γ (radius j) cutoffProfile T (U j)) :
    ∃ K : ℝ, ∀ j t, t ∈ Icc 0 T →
      Integrable (density (U j t).val) ∧ (∫ x, ‖density (U j t).val x‖) ≤ K ∧
      Barrier.Entropy.total γ cutoffProfile U t j +
        radius j * (∫ s in Ioc 0 t, heat (U j s)) ≤ 2 * K := by
  obtain ⟨C,b⟩ := (h.energy n).bddAbove_range
  have hm : 1 ≤ (initialCap M)^n :=
    one_le_pow₀ (by unfold initialCap; linarith [Equilibrium.cap_one])
  let K := Real.log ((initialCap M)^n) + (C + 6 * n * T) +
    ∫ x : Config n, Real.exp (-energy x)
  have d (j t) (ht : t ∈ Icc 0 T) :
      Integrable (density (U j t).val) ∧ (∫ x, ‖density (U j t).val x‖) ≤ K := by
    have a := u j
    have r : Integrable (fun x => energy x * U j 0 x) := by
      simpa only [mul_comm (energy _)] using (U j 0).expect_int.mp a.moment
    obtain ⟨i,z⟩ := a.pde.energy_identity
      (a.pde.weak (rate_cont γ a.heat_pos a.cut.cont a.cut.near) a.rhs)
      (fun s _ x => (U j s).nonneg x) (U j 0).int r ht
    have cap (x) : U j t x ≤ (initialCap M)^n := by
      simpa only [one_mul] using a.pde.signed_le (σ := 1) (B := (initialCap M)^n)
        (radius_pos _).le (fun r => (a.cut.unit r).1)
        (fun y => by rw [e,one_mul]; exact h.tensor_cap j n y) ht x
    obtain ⟨k,q⟩ := density_bound (U j t) hm cap i
    refine ⟨k,q.trans ?_⟩
    have l : (∫ x, energy x * U j 0 x) ≤ C := by
      rw [e]
      simpa only [PDF.expect,mul_comm (energy _)] using b (mem_range_self j)
    have w : 6 * (n:ℝ) * radius j * t ≤ 6 * n * T :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0 ≤ 6 * (n:ℝ))
        (show radius j ≤ 1 from shrink_le j)) ht.1).trans
          (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    rw [z,(U j 0).mass,mul_one]
    exact add_le_add (add_le_add le_rfl (add_le_add l w)) le_rfl
  have en (j t) (ht : t ∈ Icc 0 T) : |(U j t).entropy| ≤ K :=
    (norm_integral_le_integral_norm (density (U j t).val)).trans (d j t ht).2
  refine ⟨K,fun j t ht => ⟨(d j t ht).1,(d j t ht).2,?_⟩⟩
  linarith [(abs_le.mp (en j t ht)).1,
    (abs_le.mp (en j 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))).2,
    (balance_of_flows u ht j).2]

end KacLandau.Appendix
end

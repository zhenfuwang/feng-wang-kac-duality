import KacLandau.EntropyBalance

/-!
# Weak-limit entropy inequality from the classical equations

Regularity of each angular derivative is needed only at almost every time.
This follows from the balance, and suffices for the dual lower bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {P : PDF (Config n)}
  {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem Flow.pair_continuous (a : Flow γ ε χ T G) : PairContinuous T G := by
  intro φ i s hs
  obtain ⟨M,r⟩ := a.pde.bounded
  simp_rw [PDF.expect]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun u => (G u).meas.aestronglyMeasurable.mul i.1) ?_
    (i.norm.const_mul M) (ae_of_all _ fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_eq_abs (G u x)]
    exact mul_le_mul_of_nonneg_right (r u hu x) (norm_nonneg _)
  have c : ContinuousOn (fun u => G u x) (Icc 0 T) :=
    a.pde.cont.comp' (f := fun u => (u,x)) (by fun_prop) (fun _ hu => ⟨hu,mem_univ _⟩)
  exact (c s hs).tendsto.mul_const _

theorem action_bound (a : ∀ m, Flow γ (radius m) χ T (F m)) (ht : t ∈ Icc 0 T)
    (lim : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    {u : ℝ → Config n → ℝ} (r : Step γ k u) :
    Tendsto (fun m => action (F m) t u) subnet (𝓝 (action G t u)) ∧
    ∀ᶠ m in subnet, action (F m) t u ≤ total γ χ F t m := by
  have cut := (a 0).cut
  have p (m : ℕ) := (a m).pair_continuous
  have q : PairContinuous T G := fun φ i =>
    (lim _ i).continuousOn (Frequently.of_forall fun m => p m φ i)
  have j (m : ℕ) := r.integrable cut (p m)
  refine ⟨integral_uniform j (r.integrable cut q) (r.uniform cut lim) ht,?_⟩
  filter_upwards [(radius_lim.mono_left subnet_le).eventually
    (gt_mem_nhds (half_pos (radius_pos k)))] with m hm
  refine integral_mono_ae ((j m).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    ((a m).finite ht) ?_
  filter_upwards [(a m).regular_ae ht] with s hs
  exact r.le cut hm hs s

/-- The integrated weak solution inherits the entropy inequality, with
both the energy and the entropy hypotheses imposed only at time zero.
No regularized entropy inequality or derivative bound is an input. -/
theorem entropy_inequality {M : ℝ} (a : ∀ m, Flow γ (radius m) χ T (F m))
    (w : IntegratedWeak (landauMaster γ n) T P G) (ht : t ∈ Icc 0 T)
    (hm : 1 ≤ M) (cap : ∀ m x, F m 0 x ≤ M) (q : ∀ x, G t x ≤ M)
    (j : Integrable energy (G 0).prob)
    (e : Tendsto (fun m => ∫ x, energy x ∂(F m 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(G 0).prob)))
    (lim : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    (initial : Tendsto (fun m => (F m 0).entropy) subnet (𝓝 (G 0).entropy)) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧ dissipation γ G t ≤ liminf (total γ χ F t) subnet ∧
    (G t).entropy + dissipation γ G t ≤ (G 0).entropy := by
  have b := balance_of_flows a ht
  obtain ⟨ei,ej,y⟩ := energy_convergence w j ht (a 0).cut
    (fun m => (a m).pde) (fun m => (a m).rhs) (fun m => (a m).moment) e
  have r (m : ℕ) : ∀ᵐ x, F m t x ≤ M :=
    ae_of_all _ fun x => by
      simpa only [one_mul] using (a m).pde.signed_le (σ := 1) (B := M)
        (radius_pos _).le (fun r => ((a m).cut.unit r).1) (fun z => by simpa using cap m z) ht x
  have lower := fun s (hs : s < (G t).entropy) => entropy_lower hm r q ei ej (fun g i => (lim g i).tendsto_at ht) y hs
  have bd : IsBoundedUnder (· ≤ ·) subnet (total γ χ F t) := by
    refine isBoundedUnder_of_eventually_le
      (a := (G 0).entropy - (G t).entropy + 2) ?_
    filter_upwards [initial.eventually (gt_mem_nhds
      (show (G 0).entropy < (G 0).entropy + 1 by linarith)),
      lower ((G t).entropy - 1) (by linarith)] with m hm hm'
    linarith [b.upper m]
  have v : liminf (total γ χ F t) subnet ∈ upperBounds (⋃ k, costs γ G t k) := by
    intro z hz
    obtain ⟨k,u,r,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨l,p⟩ := action_bound a ht lim (show Step γ k u from r)
    exact l.liminf_eq.symm.le.trans
      (liminf_le_liminf p l.isBoundedUnder_ge bd.isCoboundedUnder_ge)
  have z : 0 ∈ ⋃ k, costs γ G t k := mem_iUnion.mpr ⟨0,zero_cost⟩
  have sup := isLUB_csSup ⟨0,z⟩ ⟨_,v⟩
  refine ⟨sup,sup.1 z,sup.2 v,?_⟩
  rw [← le_sub_iff_add_le']
  refine sup.2 ?_
  intro u hu
  obtain ⟨k,u,r,rfl⟩ := mem_iUnion.mp hu
  obtain ⟨l,p⟩ := action_bound a ht lim (show Step γ k u from r)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have g := initial.sub_const ((G t).entropy - δ)
  rw [show (G 0).entropy - (G t).entropy + δ =
    (G 0).entropy - ((G t).entropy - δ) by ring]
  refine le_of_tendsto_of_tendsto l g ?_
  filter_upwards [p,lower ((G t).entropy - δ) (by linarith)] with m hm hn
  linarith [b.upper m]

end KacLandau.Barrier.Entropy
end

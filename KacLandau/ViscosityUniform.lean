import KacLandau.ViscosityCompact

/-! # Equicontinuity on the time slab and uniform weak convergence -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Barrier

variable {κ : ℕ → ℕ} {n : ℕ} {T γ M : ℝ} {χ : ℝ → ℝ}
  {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem uniform_lipschitz {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C : ℝ}
    (l : ∀ x ∈ Icc 0 T, Tendsto (fun m => u m x) subnet (𝓝 (v x)))
    (b : ∀ m, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist (u m x) (u m y) ≤ C * dist x y) :
    TendstoUniformlyOn u v subnet (Icc 0 T) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  have c : ContinuousAt (fun y => C * dist x y) x := by fun_prop
  have j := c.eventually (gt_mem_nhds (show C * dist x x < ε/3 by simp; positivity))
  refine ⟨Icc 0 T ∩ {y | C * dist x y < ε/3}, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds j), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (l x hx) (ε/3) (by positivity)] with m hm
  intro y hy
  have k := le_of_tendsto' ((l x hx).dist (l y hy.1)) fun a => b a x hx y hy.1
  rw [dist_comm (u m x)] at hm
  refine (dist_triangle _ (v x) _).trans_lt ?_
  rw [dist_comm (v y)]
  linarith [dist_triangle (v x) (u m x) (u m y),b m x hx y hy.1,
    show C * dist x y < ε/3 from hy.2]

variable {r : ℕ → ℝ}

theorem Viscous.uniform (h : Viscous γ χ T P F r) (hk : ∀ j, r j ∈ Ioc 0 1)
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (lim : ∀ t ∈ Icc 0 T, (∀ᵐ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t))
    (φ : Config n → ℝ) (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨B,i,b⟩ := test_majorant_of_range hk cut lo hi d k
  refine uniform_lipschitz (C := M * ∫ x, B x) (fun t ht => (lim t ht).2.extend hc
    (.of_forall fun a => cap a t ht) ((lim t ht).1)
    (d.continuous.integrable_of_hasCompactSupport k)) ?_
  intro m s hs t ht
  obtain ⟨j,e⟩ := (h m).equation φ d k
  rw [dist_eq_norm_sub,e s hs,e t ht,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_of_le hs.1,← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (j.mono_set (Icc_subset_Icc_right hs.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (j.mono_set (Icc_subset_Icc_right ht.2))),Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hy' := uIcc_subset_Icc ht hs (uIoc_subset_uIcc hy)
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := F m y) hc (cap m y hy')
  rw [a.expect,norm_mul,Real.norm_of_nonneg hc.le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((pair_le (b m).1 _).trans
    (integral_mono (b m).1.abs i (b m).2)) hc.le

theorem Along.uniform (h : Along γ χ T P F κ)
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (lim : ∀ t ∈ Icc 0 T, (∀ᵐ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t))
    (φ : Config n → ℝ) (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) :=
  Viscous.uniform (r := radius ∘ κ) h (fun j => radius_sizes.range (κ j)) cut lo hi hc cap lim φ d k

end KacLandau.Barrier
end

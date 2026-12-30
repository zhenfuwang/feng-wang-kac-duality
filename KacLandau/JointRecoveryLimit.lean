import KacLandau.JointRecoveryCompact

/-! # Identifying the smoothed sequence with the weak master equation -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

theorem Flow.uniform (h : Flow γ T P F r) (hk : ∀ j, r j ∈ Set.Ioc 0 1)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (lim : ∀ t ∈ Icc 0 T, (∀ᵐ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t))
    (φ : Config n → ℝ) (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨B,i,b⟩ := domination hk lo hi d k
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

theorem Flow.moving (h : Flow γ T P F r) (hk : ∀ j, r j ∈ Set.Ioc 0 1)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (lim : ∀ t ∈ Icc 0 T, (∀ᵐ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t))
    {u : ℕ → Config n → ℝ} {v : Config n → ℝ}
    (i : ∀ m, Integrable (u m)) (j : Integrable v)
    (a : Tendsto (fun m => lOne (u m - v)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun m t => ∫ x, u m x ∂(F m t).prob)
      (fun t => ∫ x, v x ∂(G t).prob) subnet (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨φ,k,d,r⟩ := lOne_approx j (show 0 < ε / 4 / M by positivity)
  have y := (le_div_iff₀ hc).mp r
  have e := h.uniform hk lo hi hc cap lim φ (d.of_le (by norm_cast)) k
  have z : Integrable φ := d.continuous.integrable_of_hasCompactSupport k
  have b (Q : PDF (Config n)) (l : ∀ᵐ x, Q x ≤ M) {f g : Config n → ℝ}
      (p : Integrable f) (q : Integrable g) :
      dist (∫ x, f x ∂Q.prob) (∫ x, g x ∂Q.prob) ≤ lOne (f - g) * M := by
    obtain ⟨w⟩ := Scheme.Start.exists_of_cap (P := Q) hc l
    rw [w.expect,w.expect,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc,mul_comm]
    exact mul_le_mul_of_nonneg_right (pair_diff p q w.test) hc.le
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e (ε/4) (by positivity),
    ((a.mul_const M).mono_left subnet_le).eventually (gt_mem_nhds
      (by rw [zero_mul]; positivity : 0 * M < ε/4))] with m em am
  intro t ht
  have l := (b _ (cap m t ht) j z).trans y
  have m' := (b _ (cap m t ht) (i m) j).trans am.le
  refine (dist_triangle _ (∫ x, φ x ∂(G t).prob) _).trans_lt ?_
  refine (add_le_add ((b _ ((lim t ht).1) j z).trans y)
    (dist_triangle _ (∫ x, φ x ∂(F m t).prob) _)).trans_lt ?_
  rw [dist_comm (∫ x, φ x ∂(F m t).prob) (∫ x, u m x ∂(F m t).prob)]
  linarith [em t ht, dist_triangle (∫ x, u m x ∂(F m t).prob)
    (∫ x, v x ∂(F m t).prob) (∫ x, φ x ∂(F m t).prob)]

theorem Flow.exists_limit (h : Flow γ T P F r)
    (hk : Sizes r)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (p₀ : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  obtain ⟨L,l⟩ := h.compact hk initial hc cap
  let U (t : ℝ) := if t = 0 then P₀ else L t
  have z : U 0 = P₀ := ite_eq_left rfl
  have r (t) (ht : t ∈ Icc 0 T) :
      (∀ᵐ x, U t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (U t) := by
    by_cases e : t = 0
    · subst t
      rw [z]
      refine ⟨p₀,fun φ d k => ?_⟩
      simp only [(h _).initial]
      exact (initial φ d k).mono_left subnet_le
    rw [show U t = L t from ite_eq_right e]
    exact ⟨ae_of_all _ (l t ht).1,(l t ht).2⟩
  have b (t) (ht : t ∈ Icc 0 T) := (r t ht).1
  refine ⟨U,⟨by rw [z], ⟨M,(ae_restrict_mem measurableSet_Icc).mono b⟩,?_⟩,
    fun φ i => h.moving hk.range lo hi hc cap r (fun _ => i) i (by simp [lOne])⟩
  intro φ d k
  obtain ⟨_,_,e⟩ := domination hk.range lo hi d k
  have q := h.moving hk.range lo hi hc cap r (fun m => (e m).1) (master_consistent lo hi n φ d k).int'
    (generator_lOne hk lo hi d k)
  have c := weak_pairing (F := U) (fun g dg kg =>
    (h.uniform hk.range lo hi hc cap r g dg kg).continuousOn
      (Frequently.of_forall fun m => (h m).cont dg kg)) hc b
    (master_consistent lo hi n φ d k).int'
  refine ⟨c.integrableOn_Icc,fun t ht => ?_⟩
  have y := integral_uniform (fun m => ((h m).equation φ d k).1) c.integrableOn_Icc q ht
  have v {s} (hs : s ∈ Icc 0 T) := (h.uniform hk.range lo hi hc cap r φ d k).tendsto_at hs
  have u := v (left_mem_Icc.mpr (ht.1.trans ht.2))
  simp only [z,(h _).initial] at u
  exact tendsto_nhds_unique (v ht)
    ((u.add y).congr fun m => (((h m).equation φ d k).2 t ht).symm)


end KacLandau.JointFisher.Recovery
end

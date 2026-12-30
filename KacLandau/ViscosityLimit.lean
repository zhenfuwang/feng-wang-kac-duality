import KacLandau.ViscosityUniform

/-! # Passing the regularized equation to the limit in Appendix A -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Barrier
variable {κ : ℕ → ℕ} {n : ℕ} {T γ M : ℝ} {χ : ℝ → ℝ}
  {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}
  {P₀ : PDF (Config n)}

variable {ρ : ℕ → ℝ}

theorem Viscous.moving (h : Viscous γ χ T P F ρ) (hk : ∀ j, ρ j ∈ Ioc 0 1)
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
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
  have e := h.uniform hk cut lo hi hc cap lim φ (d.of_le (by norm_cast)) k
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

theorem integral_uniform {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (i : ∀ m, IntegrableOn (u m) (Icc 0 T)) (j : IntegrableOn v (Icc 0 T))
    (e : TendstoUniformlyOn u v subnet (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => ∫ x in Ioc 0 t, u m x) subnet (𝓝 (∫ x in Ioc 0 t, v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht' := ht.1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e (ε / (t+1)) (by positivity)] with m hm
  have s : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [dist_comm,dist_eq_norm_sub,← integral_sub (j.mono_set s) ((i m).mono_set s)]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (fun x hx => (dist_eq_norm_sub _ _).symm.le.trans (hm x (s hx)).le)).trans_lt ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

/-- Appendix A, extraction and identification of the distributional solution
from uniformly bounded positive-viscosity solutions. -/
theorem Viscous.exists_limit (h : Viscous γ χ T P F ρ)
    (hk : Sizes ρ) (cut : Truncation χ)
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
    fun φ i => h.moving hk.range cut lo hi hc cap r (fun _ => i) i (by simp [lOne])⟩
  intro φ d k
  obtain ⟨_,_,e⟩ := hk.test_majorant cut lo hi d k
  have q := h.moving hk.range cut lo hi hc cap r (fun m => (e m).1) (master_consistent lo hi n φ d k).int'
    (hk.regularized_lOne cut lo hi d k)
  have c := weak_pairing (F := U) (fun g dg kg =>
    (h.uniform hk.range cut lo hi hc cap r g dg kg).continuousOn
      (Frequently.of_forall fun m => (h m).cont dg kg)) hc b
    (master_consistent lo hi n φ d k).int'
  refine ⟨c.integrableOn_Icc,fun t ht => ?_⟩
  have y := integral_uniform (fun m => ((h m).equation φ d k).1) c.integrableOn_Icc q ht
  have v {s} (hs : s ∈ Icc 0 T) := (h.uniform hk.range cut lo hi hc cap r φ d k).tendsto_at hs
  have u := v (left_mem_Icc.mpr (ht.1.trans ht.2))
  simp only [z,(h _).initial] at u
  exact tendsto_nhds_unique (v ht)
    ((u.add y).congr fun m => (((h m).equation φ d k).2 t ht).symm)

theorem Along.moving (h : Along γ χ T P F κ)
    (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (lim : ∀ t ∈ Icc 0 T, (∀ᵐ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t))
    {u : ℕ → Config n → ℝ} {v : Config n → ℝ}
    (i : ∀ m, Integrable (u m)) (j : Integrable v)
    (a : Tendsto (fun m => lOne (u m - v)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun m t => ∫ x, u m x ∂(F m t).prob)
      (fun t => ∫ x, v x ∂(G t).prob) subnet (Icc 0 T) :=
  Viscous.moving (ρ := radius ∘ κ) h (fun j => radius_sizes.range (κ j)) cut lo hi hc cap lim i j a

theorem Along.exists_limit (h : Along γ χ T P F κ)
    (hk : Tendsto κ atTop atTop) (cut : Truncation χ)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (p₀ : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) :=
  Viscous.exists_limit (ρ := radius ∘ κ) h (radius_sizes.select hk) cut lo hi initial hc p₀ cap

theorem Approximation.exists_limit (h : Approximation γ χ T P F) (cut : Truncation χ)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (p₀ : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M) :
    ∃ G : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T P₀ G ∧
      ∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T) := by
  exact Along.exists_limit (κ := id) h tendsto_id cut lo hi initial hc p₀ cap

end KacLandau.Barrier
end

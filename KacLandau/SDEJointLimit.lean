import KacLandau.SDEJointMaximal

/-! # Uniform convergence of fast approximations to continuous martingales -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Y V : ℝ≥0 → Ω → ℝ} {z w : Lp ℝ 2 μ}

theorem Represents.add (h : Represents F Y z) (g : Represents F V w) :
    Represents F (Y + V) (z + w) := by
  refine ⟨fun t => (h.adapted t).add (g.adapted t),?_,
    fun t => (h.integrable t).add (g.integrable t),?_⟩
  · filter_upwards [h.cont,g.cont] with q a b
    exact a.add b
  intro t B b
  rw [Pi.add_apply,integral_add' (h.integrable t).integrableOn (g.integrable t).integrableOn,
    h.terminal t b,g.terminal t b,integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add z w)),
    integral_add' ((Lp.memLp z).integrable (by norm_num)).integrableOn
      ((Lp.memLp w).integrable (by norm_num)).integrableOn]

omit [IsProbabilityMeasure μ] in
theorem Represents.smul (h : Represents F Y z) (c : ℝ) :
    Represents F (c • Y) (c • z) := by
  refine ⟨fun t => (h.adapted t).const_mul c,?_,
    fun t => (h.integrable t).const_mul c,?_⟩
  · filter_upwards [h.cont] with q a
    exact continuous_const.mul a
  intro t B b
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c z))]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h.terminal t b]

theorem Represents.sub (h : Represents F Y z) (g : Represents F V w) :
    Represents F (Y - V) (z - w) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

def rate (k : ℕ) : ℝ := (1/2)^k

theorem ae_bound {Y : ℕ → ℝ≥0 → Ω → ℝ} {z : ℕ → Lp ℝ 2 μ}
    (h : ∀ k, Represents F (Y k) (z k)) (e : ∀ k, ‖z k‖ ≤ 2*(rate k)^2) :
    ∀ᵐ q ∂μ, ∀ᶠ k in atTop, ∀ t, Y k t q ≤ rate k := by
  let D := TopologicalSpace.denseSeq ℝ≥0
  let E (k : ℕ) := ⋃ i, {q | rate k ≤ Y k (D i) q}
  have a (k) : μ (E k) ≤ ENNReal.ofReal (2*rate k) := by
    have p : 0 < rate k := by unfold rate; positivity
    refine ((h k).maximal p).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ p).mpr ?_))
    exact (e k).trans (by rw [sq,mul_assoc])
  have b := ae_eventually_notMem (μ := μ) (s := E)
    (ne_top_of_le_ne_top (summable_geometric_two.mul_left 2).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum a))
  filter_upwards [b,ae_all_iff.mpr (fun k => (h k).cont)] with q r g
  filter_upwards [r] with k hk
  intro t
  exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on
    (p := fun s => Y k s q ≤ rate k) t (isClosed_le (g k) continuous_const)
    (fun i => le_of_not_ge (fun hi => hk (mem_iUnion.mpr ⟨i,hi⟩)))

omit [IsProbabilityMeasure μ] in
theorem uniform_limit {f : ℕ → ℝ≥0 → ℝ} (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ k in atTop, ∀ t, ‖f (k+1) t - f k t‖ ≤ rate k) :
    ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ t, Tendsto (fun k => f k t) atTop (𝓝 (g t)) := by
  obtain ⟨N,u⟩ := eventually_atTop.1 h
  let d (j : ℕ) (t : ℝ≥0) := f (j+1+N) t - f (j+N) t
  have r : Summable (fun j => rate (j+N)) := (summable_nat_add_iff N).mpr summable_geometric_two
  have a := tendstoUniformly_tsum_nat (f := d) r fun j t => by
    unfold d
    rw [show j+1+N = j+N+1 by omega]
    exact u _ (by omega) t
  have b : Continuous (fun t => ∑' j, d j t) :=
    a.continuous (Eventually.frequently (Eventually.of_forall fun _ =>
      continuous_finsetSum _ fun j _ => (hc _).sub (hc _)))
  refine ⟨_,b.add (hc N),fun t => (tendsto_add_atTop_iff_nat N).mp ?_⟩
  refine ((a.tendsto_at t).add (tendsto_const_nhds (x := f N t))).congr'
    (Eventually.of_forall fun k => ?_)
  change (∑ j ∈ Finset.range k, d j t) + f N t = _
  rw [show (∑ j ∈ Finset.range k, d j t) = f (k+N) t - f (0+N) t from
    Finset.sum_range_sub (fun j => f (j+N) t) k,zero_add,sub_add_cancel]

theorem path_limit {Y : ℕ → ℝ≥0 → Ω → ℝ} {z : ℕ → Lp ℝ 2 μ}
    (h : ∀ k, Represents F (Y k) (z k)) (e : ∀ k, ‖z (k+1) - z k‖ ≤ 2*(rate k)^2) :
    ∃ V : ℝ≥0 → Ω → ℝ, ∀ᵐ q ∂μ, Continuous (fun t => V t q) ∧
      ∀ t, Tendsto (fun k => Y k t q) atTop (𝓝 (V t q)) := by
  have hq : ∀ᵐ q ∂μ, ∃ g : ℝ≥0 → ℝ, Continuous g ∧
      ∀ t, Tendsto (fun k => Y k t q) atTop (𝓝 (g t)) := by
    filter_upwards [ae_bound (fun k => (h (k+1)).sub (h k)) e,
      ae_bound (fun k => (h k).sub (h (k+1))) (fun k => (norm_sub_rev _ _).le.trans (e k)),
      ae_all_iff.mpr (fun k => (h k).cont)] with q p m c
    apply uniform_limit c
    filter_upwards [p,m] with k a b
    intro t
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by rw [neg_le,neg_sub]; exact b t,a t⟩
  classical
  let g (q : Ω) := if h : ∃ f : ℝ≥0 → ℝ, Continuous f ∧
      ∀ t, Tendsto (fun k => Y k t q) atTop (𝓝 (f t)) then h.choose else 0
  refine ⟨fun t q => g q t,?_⟩
  filter_upwards [hq] with q p
  unfold g
  simp only [dite_eq_left p]
  exact p.choose_spec

end Terminal
end KacLandau.SDE.Driver
end

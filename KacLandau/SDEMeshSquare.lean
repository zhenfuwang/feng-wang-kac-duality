import KacLandau.SDEMeshCap

/-! # Square estimates and bounded continuous approximation -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


variable {Y : Config n → EuclideanSpace ℝ (Channel n)}

theorem approximate_row (d : MemLp Y 2 volume) {δ : ℝ} (p : 0 < δ) :
    ∃ g : BoundedContinuousFunction (Config n) E, MemLp (⇑g) 2 volume ∧
      (∫ x, ‖Y x - g x‖ ^ 2) ≤ δ := by
  obtain ⟨g,j,e,b⟩ := d.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (Real.sqrt_pos.mpr p)
  obtain ⟨R,w⟩ := j.exists_bound_of_continuous e.continuous
  have i : MemLp g 2 volume := e.continuous.memLp_of_hasCompactSupport j
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g e.continuous R w,i,?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),← Lp.norm_toLp _ (d.sub i)] at h
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.sq_sqrt p.le,← real_inner_self_eq_norm_sq,L2.inner_def] at k
  refine le_trans (le_of_eq (integral_congr_ae ?_)) k
  filter_upwards [(d.sub i).coeFn_toLp] with x r
  rw [r,Pi.sub_apply,real_inner_self_eq_norm_sq]
  rfl

omit [IsProbabilityMeasure μ] in
theorem add_square {g w : Ω → E} (d : MemLp g 2 μ) (j : MemLp w 2 μ) :
    (∫ q, ‖g q + w q‖ ^ 2 ∂μ) ≤
      2 * ((∫ q, ‖g q‖ ^ 2 ∂μ) + ∫ q, ‖w q‖ ^ 2 ∂μ) := by
  have a := (memLp_two_iff_integrable_sq_norm d.1).mp d
  have b := (memLp_two_iff_integrable_sq_norm j.1).mp j
  rw [← integral_add a b,← integral_const_mul]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm (d.add j).1).mp (d.add j))
    ((a.add b).const_mul 2) (fun q => ?_)
  change ‖g q + w q‖ ^ 2 ≤ 2 * (‖g q‖ ^ 2 + ‖w q‖ ^ 2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
    nlinarith [sq_nonneg (‖g q‖ - ‖w q‖)])

theorem bounded_limit (g : BoundedContinuousFunction (Config n) E)
    (c : ∀ q, Continuous (fun t => X t q)) (w : ∀ t, StronglyMeasurable (X t))
    {r : ℕ → ℝ≥0} (l : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun k => ∫ q, ‖g (X (r k) q) - g (X t q)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (μ := μ) Ω ℝ]
  have a (u) := g.continuous.comp_stronglyMeasurable (w u)
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((a (r k)).sub (a t)).norm.aestronglyMeasurable.pow 2)
    (integrable_const ((‖g‖ + ‖g‖) ^ 2)) ?_ ?_
  · intro k
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) 2
  filter_upwards with q
  have e : Tendsto (fun k => g (X (r k) q)) atTop (𝓝 (g (X t q))) :=
    (g.continuous.comp (c q)).continuousAt.tendsto.comp l
  simpa using (e.sub_const (g (X t q))).norm.pow 2

end WienerIntegral
end KacLandau.SDE.Driver
end

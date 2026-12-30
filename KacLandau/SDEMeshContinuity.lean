import KacLandau.SDEMeshSquare

/-! # Strong continuity of Borel observables under bounded marginal densities -/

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


variable {Y : Config n → EuclideanSpace ℝ (Channel n)} {C : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Capped.diff_bound (H : Capped X μ C) (a : Measurable Y) (b : MemLp Y 2 volume)
    (s t : ℝ≥0) :
    (∫ q, ‖Y (X s q) - Y (X t q)‖ ^ 2 ∂μ) ≤ 4 * (C * ∫ x, ‖Y x‖ ^ 2) := by
  obtain ⟨d,e⟩ := H.bound a b s
  obtain ⟨j,k⟩ := H.bound a b t
  have r := add_square d j.neg
  simp only [Pi.neg_apply,Function.comp_apply,norm_neg,← sub_eq_add_neg] at r
  exact r.trans (by linarith)

theorem Capped.limit (H : Capped X μ C) (a : Measurable Y) (b : MemLp Y 2 volume)
    (c : ∀ q, Continuous (fun t => X t q)) (w : ∀ t, StronglyMeasurable (X t))
    {r : ℕ → ℝ≥0} (l : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun k => ∫ q, ‖Y (X (r k) q) - Y (X t q)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall
    (fun k => hu.trans_le (integral_nonneg fun _ => sq_nonneg _)),?_⟩
  intro ε hε
  have p := H.pos
  obtain ⟨g,j,e⟩ := approximate_row b (show 0 < ε / (16*C) by positivity)
  have y : C * (∫ x, ‖Y x - g x‖ ^ 2) ≤ ε / 16 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 16*C)] at e
    linarith
  have d : Measurable (Y - ⇑g) := a.sub g.continuous.measurable
  have h (s) := (H.bound d (b.sub j) s).1
  have m' (s) := (H.bound g.continuous.measurable j s).1
  filter_upwards [(bounded_limit (μ := μ) g c w l).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))] with k hk
  have z := add_square ((h (r k)).sub (h t)) ((m' (r k)).sub (m' t))
  have v := H.diff_bound d (b.sub j) (r k) t
  simp only [Pi.sub_apply,Function.comp_apply] at v z
  have eq (q : Ω) : Y (X (r k) q) - g (X (r k) q) - (Y (X t q) - g (X t q)) +
      (g (X (r k) q) - g (X t q)) = Y (X (r k) q) - Y (X t q) := by abel
  simp_rw [eq] at z
  change (∫ q, ‖g (X (r k) q) - g (X t q)‖ ^ 2 ∂μ) < ε / 4 at hk
  linarith only [v,z,hk,y]

end WienerIntegral
end KacLandau.SDE.Driver
end

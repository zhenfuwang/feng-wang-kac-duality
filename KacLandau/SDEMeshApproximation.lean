import KacLandau.SDEMeshGrid
import KacLandau.SDEMeshContinuity

/-! # Mean square convergence of left-endpoint integrands -/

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


def processRow (X : ℝ≥0 → Ω → Config n) (Y : Config n → E) (t : ℝ≥0) :=
  (Ioc (0:ℝ) t ×ˢ (Set.univ : Set Ω)).indicator (fun z => Y (X z.1.toNNReal z.2))

theorem gain_process (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) :
    L.RepresentsGain I (processRow X (row γ f) t) (compensated γ (liftPath X) f t) := by
  unfold compensated liftPath
  simpa [RepresentsGain,processRow,testRow_eq] using
    L.ordered_test I d j (show 0 ≤ t from zero_le) MeasurableSet.univ

theorem gain_mem {g : ℝ × Ω → E} {z : Source n Ω → ℝ} (h : L.RepresentsGain I g z) :
    MemLp g 2 ν := by
  obtain ⟨v,r,_⟩ := h
  exact (Lp.memLp v).ae_eq r

variable {Y : Config n → EuclideanSpace ℝ (Channel n)} {C : ℝ}

theorem Capped.approximation (H : Capped X μ C) (a : Measurable Y) (b : MemLp Y 2 volume)
    (c : ∀ q, Continuous (fun t => X t q)) (w : ∀ t, StronglyMeasurable (X t))
    (i : ∀ k, MemLp (steps X Y t k) 2 ν) (j : MemLp (processRow X Y t) 2 ν) :
    Tendsto (fun k => ∫ u, ‖steps X Y t k u - processRow X Y t u‖ ^ 2 ∂ν)
      atTop (𝓝 0) := by
  let D (k : ℕ) (u : ℝ × Ω) := ‖steps X Y t k u - processRow X Y t u‖ ^ 2
  have e (k) : Integrable (D k) ν :=
    (memLp_two_iff_integrable_sq_norm ((i k).sub j).1).mp ((i k).sub j)
  let J (k : ℕ) (u : ℝ) := ∫ q, D k (u,q) ∂μ
  let R := 4 * (C * ∫ x, ‖Y x‖ ^ 2)
  have z (k : ℕ) {u : ℝ} (h : u ∉ Ioc (0:ℝ) t) : J k u = 0 := by
    simp [J,D,processRow,h,steps_outside X Y k h]
  have y (k : ℕ) {u : ℝ} {p : Fin (k+1)} (h : u ∈ cell t k p) :
      J k u = ∫ q, ‖Y (X (SDE.mesh k t p).toNNReal q) - Y (X u.toNNReal q)‖ ^ 2 ∂μ := by
    simp [J,D,processRow,cell_subset t k p h,steps_inside X Y h]
  suffices l : Tendsto (fun k => ∫ u, J k u) atTop (𝓝 0) from
    l.congr (fun k => (integral_prod _ (e k)).symm)
  rw [← integral_zero (μ := volume) ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun k => (e k).integral_prod_left.aestronglyMeasurable)
    ((integrableOn_const (s := Ioc (0:ℝ) t) (C := R)
      (by simp)).integrable_indicator measurableSet_Ioc) ?_ ?_
  · intro k
    filter_upwards with u
    by_cases h : u ∈ Ioc (0:ℝ) t
    · obtain ⟨p,d⟩ := cell_exists k h
      rw [y k d,indicator_of_mem h,Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact H.diff_bound a b _ _
    rw [z k h,indicator_of_notMem h,norm_zero]
  filter_upwards with u
  by_cases h : u ∈ Ioc (0:ℝ) t
  · choose p d using fun k => cell_exists k h
    exact (H.limit a b c w (left_limit d)).congr (fun k => (y k (d k)).symm)
  simp [z _ h]

end WienerIntegral
end KacLandau.SDE.Driver
end

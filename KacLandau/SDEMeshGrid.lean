import KacLandau.SDEMeshCells
import KacLandau.SDEMeshPredictable
import KacLandau.SDEMeshCap

/-! # Predictable step integrands on a uniform partition -/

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


def steps (X : ℝ≥0 → Ω → Config n) (Y : Config n → E) (t : ℝ≥0) (k : ℕ) (u : ℝ × Ω) :=
  ∑ i : Fin (k+1), flat X (SDE.mesh k t i).toNNReal
    (SDE.mesh k t (i.val+1)).toNNReal Y u

omit [MeasurableSpace Ω] in
theorem steps_eq (X : ℝ≥0 → Ω → Config n) (Y : Config n → E) (t : ℝ≥0) (k : ℕ)
    (u : ℝ × Ω) : steps X Y t k u =
    ∑ i : Fin (k+1), (cell t k i).indicator (fun _ => Y (X (SDE.mesh k t i).toNNReal u.2)) u.1 := by
  refine sum_congr rfl (fun i _ => ?_)
  obtain ⟨a,b,_⟩ := mesh_bounds k i ⟨t.coe_nonneg,le_rfl⟩
  simp [flat,cell,Real.coe_toNNReal _ a,Real.coe_toNNReal _ (a.trans b),Set.indicator]

omit [MeasurableSpace Ω] in
theorem steps_inside (X : ℝ≥0 → Ω → Config n) (Y : Config n → E) {k : ℕ}
    {u : ℝ} {i : Fin (k+1)} (h : u ∈ cell t k i) (q : Ω) :
    steps X Y t k (u,q) = Y (X (SDE.mesh k t i).toNNReal q) := by
  rw [steps_eq,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact indicator_of_mem h _
  intro j _ l
  exact indicator_of_notMem (fun b => l (cell_unique b h)) _

omit [MeasurableSpace Ω] in
theorem steps_outside (X : ℝ≥0 → Ω → Config n) (Y : Config n → E) (k : ℕ)
    {u : ℝ} (h : u ∉ Ioc (0:ℝ) t) (q : Ω) : steps X Y t k (u,q) = 0 := by
  rw [steps_eq]
  exact Finset.sum_eq_zero (fun i _ => indicator_of_notMem
    (fun b => h (cell_subset t k i b)) _)

def liftPath (X : ℝ≥0 → Ω → Config n) (u : ℝ) (z : Source n Ω) :=
  X u.toNNReal z.1

def channels (c : Channel n) (v : ℝ≥0) (z : Source n Ω) : ℝ := L.candidate I c v z

theorem gain_steps {C : ℝ} (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) (k : ℕ) :
    L.RepresentsGain I (steps X (row γ f) t k)
      (stochasticSum γ (liftPath X) (L.channels I) f t k) := by
  have h (i : Fin (k+1)) := L.gain_predictable I
    (Real.toNNReal_mono (mesh_bounds k i ⟨t.coe_nonneg,le_rfl⟩).2.1)
    (row_meas γ d) (H.bound (row_meas γ d) (row_mem lo hi d j) _).1
  refine L.gain_congr I (L.gain_sum I Finset.univ _ _ h) (fun _ => rfl) ?_
  intro q
  rw [stochasticSum,Fintype.sum_prod_type]
  rfl

end WienerIntegral
end KacLandau.SDE.Driver
end

import KacLandau.SDEMeshRelations

/-! # Half-open cells for the prescribed uniform partitions -/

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


def cell (t : ℝ≥0) (k : ℕ) (i : Fin (k+1)) :=
  Ioc (SDE.mesh k t i) (SDE.mesh k t (i.val + 1))

theorem cell_subset (t : ℝ≥0) (k : ℕ) (i : Fin (k+1)) :
    cell t k i ⊆ Ioc (0:ℝ) t := by
  obtain ⟨a,_,b⟩ := mesh_bounds k i ⟨t.coe_nonneg,le_rfl⟩
  exact Ioc_subset_Ioc a b

theorem cell_unique {k : ℕ} {u : ℝ} {i j : Fin (k+1)}
    (a : u ∈ cell t k i) (b : u ∈ cell t k j) : i = j := by
  have d : Monotone (SDE.mesh k t) := by
    intro x y h
    unfold SDE.mesh
    gcongr
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((not_lt_of_ge (a.2.trans (d l))) b.1)
  · exact l
  · exact False.elim ((not_lt_of_ge (b.2.trans (d l))) a.1)

theorem cell_exists (k : ℕ) {u : ℝ} (h : u ∈ Ioc (0:ℝ) t) :
    ∃ i, u ∈ cell t k i := by
  have w (j : ℕ) (b : u ≤ SDE.mesh k t j) :
      ∃ i : ℕ, i < j ∧ u ∈ Ioc (SDE.mesh k t i) (SDE.mesh k t (i+1)) := by
    induction j with
    | zero => simp [SDE.mesh] at b; exact False.elim ((not_lt_of_ge b) h.1)
    | succ j ih =>
      rcases lt_or_ge (SDE.mesh k t j) u with p | p
      · exact ⟨j,lt_add_one _,p,b⟩
      obtain ⟨i,r,q⟩ := ih p
      exact ⟨i,r.trans (lt_add_one _),q⟩
  have e : SDE.mesh k t (k + 1) = t := by
    simp only [SDE.mesh,Nat.cast_add,Nat.cast_one]
    field_simp
  obtain ⟨i,b,d⟩ := w (k + 1) (h.2.trans e.ge)
  exact ⟨⟨i,b⟩,d⟩

theorem left_limit {u : ℝ} {j : (k : ℕ) → Fin (k+1)} (a : ∀ k, u ∈ cell t k (j k)) :
    Tendsto (fun k => (SDE.mesh k t (j k)).toNNReal) atTop (𝓝 u.toNNReal) := by
  have d : Tendsto (fun k : ℕ => (t:ℝ) / (k+1:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t:ℝ)
  have c := d.const_sub u
  rw [sub_zero] at c
  apply continuous_real_toNNReal.continuousAt.tendsto.comp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le c tendsto_const_nhds ?_
    (fun k => (a k).1.le)
  intro k
  rw [sub_le_iff_le_add]
  refine (a k).2.trans (le_of_eq ?_)
  simp only [SDE.mesh,Nat.cast_add,Nat.cast_one]
  ring

end WienerIntegral
end KacLandau.SDE.Driver
end

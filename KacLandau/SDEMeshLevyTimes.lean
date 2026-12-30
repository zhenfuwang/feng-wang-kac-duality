import KacLandau.SDEMeshLevy

/-! # Uniform partitions and the truncated modulus of a path -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver.Levy
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {V : ℝ}
  {B : Set Ω} {s t u : ℝ≥0}


def time (s t : ℝ≥0) (m k : ℕ) := (node s t m k).toNNReal

theorem time_coe (l : s ≤ t) (m k : ℕ) :
    (time s t m k : ℝ) = node s t m k :=
  Real.coe_toNNReal _ (s.coe_nonneg.trans (node_ge l m k))

theorem time_zero (s t : ℝ≥0) (m : ℕ) : time s t m 0 = s := by
  simp [time,node_zero]

theorem time_top (s t : ℝ≥0) (m : ℕ) : time s t m (m+1) = t := by
  simp [time,node_top]

theorem time_mono (l : s ≤ t) (m : ℕ) : Monotone (time s t m) :=
  fun _ _ h => Real.toNNReal_mono (node_le l m h)

theorem time_gap (l : s ≤ t) (m k : ℕ) :
    (time s t m (k+1):ℝ) - time s t m k = mesh s t m := by
  rw [time_coe l,time_coe l]
  simp only [node,Nat.cast_add,Nat.cast_one]
  ring

def jump (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m k : ℕ) :=
  X (time s t m (k+1)) - X (time s t m k)

def weight (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m : ℕ) (q : Ω) :=
  min 1 ‖fun i : Fin (m+1) => jump X s t m i q‖

omit [MeasurableSpace Ω] in
theorem weight_bound (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (m : ℕ) (q : Ω) :
    weight X s t m q ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (norm_nonneg _),min_le_left _ _⟩

omit [MeasurableSpace Ω] in
theorem weight_lim {q : Ω} (c : Continuous (fun t => X t q)) (l : s ≤ t) :
    Tendsto (fun m => weight X s t m q) atTop (𝓝 0) := by
  have h : Tendsto (mesh s t) atTop (𝓝 0) := by
    unfold mesh
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t:ℝ)-s)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun _ => ha.trans_le (weight_bound _ _ _ _ _).1),fun b hb => ?_⟩
  obtain ⟨δ,p,d⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (c.continuousOn (s := Icc s t)))
    (b/2) (half_pos hb)
  filter_upwards [h.eventually (gt_mem_nhds p)] with m hm
  have y (k) (e : k ≤ m+1) : time s t m k ∈ Icc s t := by
    have a := time_mono l m (Nat.zero_le k)
    have z := time_mono l m e
    rw [time_zero] at a
    rw [time_top] at z
    exact ⟨a,z⟩
  refine lt_of_le_of_lt ((min_le_right _ _).trans
    ((pi_norm_le_iff_of_nonneg (half_pos hb).le).mpr ?_)) (half_lt_self hb)
  intro i
  rw [jump,Pi.sub_apply,← dist_eq_norm]
  refine (d _ (y _ i.isLt) _ (y _ i.isLt.le) ?_).le
  rw [NNReal.dist_eq,time_gap l,abs_of_nonneg]
  · exact hm
  exact mesh_nn l _

omit [IsProbabilityMeasure μ] in
theorem Hyp.weight_meas (H : Hyp ℱ X μ V) (s t : ℝ≥0) (m : ℕ) :
    Measurable (weight X s t m) := by
  have a (u) := ((H.adapted u).mono (ℱ.le u)).measurable
  have b (i : ℕ) : Measurable (jump X s t m i) := (a _).sub (a _)
  have w : Measurable (fun q => fun i : Fin (m+1) => jump X s t m i q) :=
    Measurable.of_eval (fun i => b i)
  exact measurable_const.min w.norm

end KacLandau.SDE.Driver.Levy
end

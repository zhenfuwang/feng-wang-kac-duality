import KacLandau.HierarchyPatchApproximation

/-! # Best approximation on each time slice

For density it suffices to have any approximating linear combinations.
Their coefficients need no time regularity or measurability.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
variable {γ T δ : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}

theorem distance_formula {μ : Measure Velocity} {x y : Config n → ℝ}
    (i : MemLp x 2 (law n μ)) (j : MemLp y 2 (law n μ)) :
    normSq μ (x-y) = normSq μ x - 2 * (∫ z, y z * x z ∂law n μ) + normSq μ y := by
  have ij : Integrable (fun z => 2 * (y z * x z)) (law n μ) :=
    (j.integrable_mul i).const_mul 2
  rw [normSq,normSq,normSq,← integral_const_mul,← integral_sub i.integrable_sq ij,
    ← integral_add (f := fun z => x z ^ 2 - 2 * (y z * x z))
      (i.integrable_sq.sub ij) j.integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]
  ring

theorem Frame.best (F : Frame γ δ T f a v n m) (b c : Fin m → ℝ → ℝ)
    (p : F.Projection b) (sp : Rows.Spatial f T v) :
    ∀ᵐ t ∂volume.restrict (Icc δ T),
      F.distanceSq b t + normSq (f t).prob (F.sol b t - F.sol c t) = F.distanceSq c t := by
  filter_upwards [F.pythagoras b p sp,F.pair_eq c sp,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left F.positive.le) (sp n)]
    with t e d ht it
  have q : (∫ x, F.sol c t x * F.sol b t x ∂law n (f t).prob) = F.energy c t := by
    rw [F.pair c ht (F.lp b ht),Frame.energy]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i t * ·) ?_
    rw [← p.normal t ht i]
    simp only [mul_comm ((F.u i).test t _), F.pair b ht ((F.u i).lp ht)]
    apply Finset.sum_congr rfl
    intro j _
    change _ = b j t * (F.u i).gram (F.u j) t
    rw [Window.gram_comm,Window.gram_eq]
  rw [Frame.distanceSq,Frame.distanceSq,distance_formula (F.lp b ht) (F.lp c ht),
    distance_formula it (F.lp c ht),d,q,← F.energy_eq b p ht]
  unfold levelEnergy at e
  linarith only [e]

theorem System.dense_of_linear (D : System f T n) (l : LocalLimit γ T f a v n)
    (h : Regular f a) (sp : Rows.Spatial f T v)
    (ns : ∀ i, ∀ t ∈ Icc (D.δ i) T, ((D.frames l i).gram t).det ≠ 0)
    (c : ∀ i, Fin (D.m i) → ℝ → ℝ)
    (dense : ∀ᵐ t ∂times T, Tendsto (fun i => (D.frames l i).distanceSq (c i) t) atTop (𝓝 0)) :
    ∀ᵐ t ∂times T, Tendsto (fun i => D.error l i t) atTop (𝓝 0) := by
  have b (i) := (D.frames l i).best _ (c i) ((D.frames l i).projection h (ns i)) sp
  have m : ∀ᵐ t ∂volume, ∀ i, t ∈ Icc (D.δ i) T →
      D.error l i t ≤ (D.frames l i).distanceSq (c i) t := by
    refine ae_all_iff.mpr fun i => (ae_restrict_iff' measurableSet_Icc).mp ?_
    filter_upwards [b i] with t e
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq e
  unfold times at *
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at dense ⊢
  filter_upwards [dense,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae m] with t ht i u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [D.starts.eventually (gt_mem_nhds i.1)] with j hj
  exact u j ⟨le_of_lt hj,i.2⟩

end KacLandau.Hierarchy.Bridge
end

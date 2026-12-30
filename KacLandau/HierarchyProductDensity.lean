import KacLandau.HierarchyProductExhaustion

/-! # Vanishing spatial projection error without a regularity assumption on the field -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

theorem approximate_minimum {ι : Type} [Nonempty ι] (F : ι → ℝ) (p : ∀ i, 0 ≤ F i)
    {ε : ℝ} (ep : 0 < ε) : ∃ i, ∀ j, F i ≤ F j + ε := by
  obtain ⟨_,⟨i,rfl⟩,b⟩ := exists_lt_of_csInf_lt (range_nonempty F)
    (lt_add_of_pos_right (sInf (range F)) ep)
  have k : BddBelow (range F) := ⟨0,by rintro _ ⟨j,rfl⟩; exact p j⟩
  exact ⟨i,fun j => b.le.trans (add_le_add_left (csInf_le k (mem_range_self j)) _)⟩

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
include e

theorem Exhaustive.dense (sp : Rows.Spatial f T v)
    (cap : ∀ᵐ t ∂times T, MemLp (fun x => lift f (v n) (t,x)) 2) :
    ∀ᵐ t ∂times T, Tendsto (fun j => D.error l j t) atTop (𝓝 0) := by
  classical
  choose c b using fun j t => approximate_minimum (fun d : Fin (D.m j) → ℝ =>
    (D.frames l j).distanceSq (fun i _ => d i) t)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (radius_pos j)
  refine D.dense_of_linear l p.toRegular sp (e.nonsingular l) (fun j i t => c j t i) ?_
  unfold times at *
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at cap ⊢
  filter_upwards [cap,ae_restrict_mem measurableSet_Ioc] with t k ht
  let s : Time := ⟨t,ht.1⟩
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [e.total s (k.toLp _) _ (Real.sqrt_pos.mpr (half_pos ep)),
    radius_lim.eventually (gt_mem_nhds (half_pos ep))] with j hj r
  obtain ⟨d,hd⟩ := hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by exact integral_nonneg fun _ => sq_nonneg _)]
  refine lt_of_le_of_lt (b j t d) ?_
  have h : ∀ i, ((D.frames l j).u i).g = (e.u j i).g := by
    rw [D.frame_tests]
    exact e.eq j
  have w := (D.frames l j).distance_lift (e.u j) h p s (fun i _ => d i) k
  change (D.frames l j).distanceSq _ s + _ < _
  rw [w]
  have a := pow_lt_pow_left₀ hd dist_nonneg (show (2:ℕ) ≠ 0 by decide)
  rw [Real.sq_sqrt (half_pos ep).le] at a
  exact (add_lt_add a r).trans_eq (add_halves ε)

omit e in
theorem universal_projection (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (tp : 0 < T) (n : ℕ) :
    ∃ D : System f T n, ∀ v : Levels, Rows.Spatial f T v →
      ∀ A, Cap (times T) volume (lift f (v n)) A →
      ∀ l : LocalLimit γ T f a v n,
        (∀ j, ∀ t ∈ Icc (D.δ j) T, ((D.frames l j).gram t).det ≠ 0) ∧
        ∀ᵐ t ∂times T, Tendsto (fun j => D.error l j t) atTop (𝓝 0) := by
  obtain ⟨D,⟨u⟩⟩ := exhaustion (positive_reference h mom) tp n
  exact ⟨D,fun _ sp _ cap k => ⟨u.nonsingular k,u.dense k sp cap.slices⟩⟩

end KacLandau.Hierarchy.Bridge
end

import KacLandau.HierarchyProductBasis

/-! # Independence on every slice and invertibility of the moving Gram matrices -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

variable (p : Positive f a) (u : Fin m → Packet n)

theorem sum_slice (t : Time) (c : Fin m → ℝ) :
    ∀ᵐ x, (∑ i, c i • (u i).path p t : Space n) x =
      (∑ i, c i * product (u i).g x) / √((f t).tensor n x) := by
  have h (i) : ⇑(c i • (u i).path p t) =ᵐ[volume] fun x =>
      c i * rootTest f (u i).g t x := by
    filter_upwards [Lp.coeFn_smul (c i) ((u i).path p t),((u i).lp t p).coeFn_toLp]
      with x hx hy
    exact hx.trans (congrArg (c i * ·) hy)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • (u i).path p t),
    ae_all_iff.mpr h] with x e j
  rw [e,Finset.sum_apply,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (j i).trans (mul_div_assoc _ _ _).symm

theorem independent_slice (h : LinearIndependent ℝ (fun i => (u i).path p)) (t : Time) :
    LinearIndependent ℝ (fun i => (u i).path p t) := by
  refine Fintype.linearIndependent_iff.mpr fun c e => Fintype.linearIndependent_iff.mp h c ?_
  apply ContinuousMap.ext
  intro s
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.zero_apply]
  apply Lp.ext
  have k := sum_slice p u t c
  rw [e] at k
  filter_upwards [k,sum_slice p u s c,Lp.coeFn_zero ℝ 2 (volume : Measure (Config n))]
    with x hx hy hz
  have r := (div_eq_zero_iff.mp (hx.symm.trans hz)).resolve_right
    (Real.sqrt_pos.mpr (p.tensor t.2 x)).ne'
  rw [hy,r,zero_div,hz]
  rfl

theorem frame_nonsingular (h : LinearIndependent ℝ (fun i => (u i).path p))
    (F : Frame γ δ T f a v n m) (e : ∀ i, (F.u i).g = (u i).g) (ht : t ∈ Icc δ T) :
    (F.gram t).det ≠ 0 := by
  let s : Time := ⟨t,F.positive.trans_le ht.1⟩
  have d : F.gram t = Matrix.gram ℝ (fun i => (u i).path p s) := by
    ext i j
    change (F.u i).gram (F.u j) t =
      ⟪(((u i).lp s p).toLp _),(((u j).lp s p).toLp _)⟫
    rw [l2_prod,Window.gram]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Window.entry,e,rootTest,div_mul_div_comm,← sq,
      Real.sq_sqrt (((f s).tensor n).nonneg x)]
    rfl
  rw [d,Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact independent_slice p u h s

theorem finite_spans {ι : Type} (z : ι → Space n)
    (h : (Submodule.span ℝ (range z)).topologicalClosure = ⊤)
    (m : ℕ → ℕ) (r : ∀ j, Fin (m j) → ι)
    (a : ∀ i, ∀ᶠ j in atTop, i ∈ range (r j)) (w : Space n)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∃ c : Fin (m j) → ℝ, dist w (∑ i, c i • z (r j i)) < ε := by
  have y : w ∈ closure (↑(Submodule.span ℝ (range z)) : Set (Space n)) := by
    change w ∈ (Submodule.span ℝ (range z)).topologicalClosure
    rw [h]
    trivial
  obtain ⟨x,hx,d⟩ := Metric.mem_closure_iff.mp y ε ep
  have l : ∀ᶠ j in atTop, x ∈ Submodule.span ℝ (range (z ∘ r j)) := by
    clear d
    change x ∈ Submodule.span ℝ (range z) at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      filter_upwards [a i] with j hj
      obtain ⟨k,hk⟩ := hj
      exact Submodule.subset_span ⟨k,congrArg z hk⟩
    | zero => exact Eventually.of_forall fun _ => Submodule.zero_mem _
    | add _ _ _ _ b c =>
      filter_upwards [b,c] with j u v
      exact Submodule.add_mem _ u v
    | smul c _ _ b => exact b.mono fun _ u => Submodule.smul_mem _ c u
  filter_upwards [l] with j hj
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hj
  exact ⟨c,hc.symm ▸ d⟩

end KacLandau.Hierarchy.Bridge
end

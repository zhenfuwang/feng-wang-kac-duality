import KacLandau.HierarchySlicesAt

/-! # Extending a positive cylinder past an interior time -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

variable {U : ℕ → ℝ × Config n → ℝ} {Z F : ℝ × Config n → ℝ}

open Metric
variable {g : Factors n}

theorem extend_window (h : Regular f a) (p : τ ∈ Ioc 0 T)
    (c : ∀ i, HasCompactSupport (g i).val) (dt : δ < τ) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    ∃ r, τ ≤ r ∧ r ≤ T ∧ Ioc δ r ∈ 𝓝[Ioc 0 T] τ ∧
      ∀ t ∈ Icc δ r, ∀ x, product g x ≠ 0 → L/2 ≤ (f t).tensor n x := by
  let K : Set (Config n) := Set.univ.pi (fun i => tsupport (g i).val)
  have compact : IsCompact K := isCompact_univ_pi fun i => (c i).isCompact
  let S := {x : Config n | product g x ≠ 0}
  have sc : IsCompact (closure S) := by
    refine compact.of_isClosed_subset isClosed_closure (closure_minimal ?_ compact.isClosed)
    intro x hx i _
    exact subset_tsupport _ (fun e => hx (Finset.prod_eq_zero (Finset.mem_univ i) e))
  have m : Continuous (fun x => (f τ).tensor n x) := by
    simp only [PDF.tensor_apply]
    exact continuous_finsetProd _ fun i _ => (h.smooth _ p.1).continuous.comp (continuous_apply i)
  have l : closure S ⊆ {x | L ≤ (f τ).tensor n x} :=
    closure_minimal (fun x hx => lower τ (right_mem_Icc.mpr dt.le) x hx)
      (isClosed_le continuous_const m)
  let J := {z : ℝ × Config n | L/2 < (f z.1).tensor n z.2}
  have tube : ({τ} : Set ℝ) ×ˢ closure S ⊆ interior J := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s = τ at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr
      ((Trace.tensor_joint h p.1 x).preimage_mem_nhds
        (lt_mem_nhds ((half_lt_self lp).trans_le (l hx))))
  obtain ⟨U,V,o,_,u,v,b⟩ := generalized_tube_lemma isCompact_singleton sc isOpen_interior tube
  obtain ⟨ε,ep,y⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (u (mem_singleton τ)))
  refine ⟨min (τ+ε) T,le_min (by linarith) p.2,min_le_right _ _,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds dt (show τ < τ+ε by linarith))] with t ht it
    exact ⟨it.1,le_min it.2.le ht.2⟩
  intro t ht x hx
  rcases le_total t τ with d|d
  · exact (half_lt_self lp).le.trans (lower t ⟨ht.1,d⟩ x hx)
  have it : t ∈ U := by
    apply y
    rw [mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr d)]
    linarith [ht.2.trans (min_le_left (τ+ε) T)]
  have hJ : (t,x) ∈ J := interior_subset (b (show (t,x) ∈ U ×ˢ V from
    ⟨it,v (subset_closure (show x ∈ S from hx))⟩))
  exact le_of_lt hJ


end KacLandau.Hierarchy.Bridge
end

import KacLandau.HierarchySliceRoots

/-! # Fixed-time weak convergence without further extraction -/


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

def WeakAt (V : ℕ → Config n → ℝ) (w : Config n → ℝ) :=
  ∀ u : Config n → ℝ, MemLp u 2 →
    Tendsto (fun j => ∫ x, V j x * u x) atTop (𝓝 (∫ x, w x * u x))

theorem Interior.at_time (e : Interior γ T f a v Φ σ n) (h : Regular f a)
    (p : τ ∈ Ioc 0 T)
    (b : ∀ j, MemLp (sequenceAt f Φ σ n τ j) 2 ∧
      (∫ x, sequenceAt f Φ σ n τ j x ^ 2) ≤ B^2) :
    ∃ w, Measurable w ∧ MemLp w 2 ∧ (∫ x, w x ^ 2) ≤ B^2 ∧
      (∀ᵐ x, (f τ).tensor n x = 0 → w x = 0) ∧ WeakAt (sequenceAt f Φ σ n τ) w := by
  obtain ⟨w,m,i,r,l⟩ := slice_cluster b
  refine ⟨w,m,i,r,l.support i,fun u iu => ?_⟩
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,y,d⟩ := extraction_of_frequently_atTop j
  obtain ⟨w',m',i',_,l'⟩ := slice_cluster (fun j => b (ψ j))
  have z : ∀ᵐ x, 0 < (f τ).tensor n x → (w-w') x = 0 := by
    refine orthogonal_roots h p.1 (m.sub m') (i.sub i') ?_
    intro g prof _ δ L dp dt lp lower
    obtain ⟨Y,_,_,_,_,_,k⟩ := e g prof dp dt p.2 lp lower
    obtain ⟨_,dom⟩ := patch_domination g prof lp lower
    have idx := right_mem_Icc.mpr dt.le
    have q := rootTest_l2 (dom τ idx)
    have a' : Tendsto (fun j => ∫ x, sequenceAt f Φ σ n τ j x * rootTest f g τ x)
        atTop (𝓝 (Y τ)) := (k τ ⟨dt,le_rfl⟩).congr fun j =>
      sampled_as_root g j (fun x hx => lp.trans_le (lower τ idx x hx))
    have x := tendsto_nhds_unique (l _ q) (a'.mono_left subnet_le)
    have x' := tendsto_nhds_unique (l' _ q) ((a'.comp y.tendsto_atTop).mono_left subnet_le)
    simp only [Pi.sub_apply,sub_mul]
    erw [integral_sub (i.integrable_mul q) (i'.integrable_mul q),x,x',sub_self]
  have eq : w =ᵐ[volume] w' := by
    have sp : SliceLimit (sequenceAt f Φ (σ ∘ ψ) n τ) w' := l'
    filter_upwards [l.support i,sp.support i',z] with x hx hx' tx
    rcases (((f τ).tensor n).nonneg x).eq_or_lt with q|q
    · exact (hx q.symm).trans (hx' q.symm).symm
    exact sub_eq_zero.mp (tx q)
  have y' := l' _ iu
  erw [integral_congr_ae (eq.symm.mul (EventuallyEq.refl _ u))] at y'
  obtain ⟨j,hj⟩ := (y'.eventually_mem hs).exists
  exact d j hj


end KacLandau.Hierarchy.Bridge
end

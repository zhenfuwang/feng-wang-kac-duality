import KacLandau.HierarchySliceWindow

/-! # Weak continuity for the lifted representative at positive times -/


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


theorem SlicesAt.root_cont (b : SlicesAt f T v Φ σ B F) (e : Interior γ T f a v Φ σ n)
    (h : Regular f a) (p : τ ∈ Ioc 0 T) (g : Factors n)
    (m : ∀ i, Profile (g i).val) (c : ∀ i, HasCompactSupport (g i).val)
    (dp : 0 < δ) (dt : δ < τ) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    MemLp (rootTest f g τ) 2 ∧
    ContinuousWithinAt (fun t => ∫ x, F (t,x) * rootTest f g τ x) (Ioc 0 T) τ := by
  obtain ⟨r,j,k,u,s⟩ := extend_window h p c dt lp lower
  obtain ⟨Y,_,_,_,ac,_,w⟩ := b.products e g m dp (dt.trans_le j) k (half_pos lp) s
  obtain ⟨_,d⟩ := patch_domination g m (half_pos lp) s
  have near : ∀ᶠ t in 𝓝[Ioc 0 T] τ, t ∈ Icc δ r :=
    Filter.mem_of_superset u Ioc_subset_Icc_self
  have sub : 𝓝[Ioc 0 T] τ ≤ 𝓝[Icc δ r] τ :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr near)
  have a' := ac.continuousOn
  rw [uIcc_of_le (dt.trans_le j).le] at a'
  have i := rootTest_l2 (d τ ⟨dt.le,j⟩)
  refine ⟨i,moving_test_limit (V := fun t x => F (t,x)) (G := rootTest f g)
    (eventually_mem_nhdsWithin.mono fun t ht => b.bound t ht)
    (near.mono fun t ht => rootTest_l2 (d t ht)) i
    (rootTest_tendsto h p.1 nhdsWithin_le_nhds ⟨dt.le,j⟩ near d) ?_⟩
  dsimp only
  rw [w τ ⟨dt,j⟩]
  exact ((a' τ ⟨dt.le,j⟩).tendsto.mono_left sub).congr'
    ((show ∀ᶠ t in 𝓝[Ioc 0 T] τ, t ∈ Ioc δ r from u).mono (fun t ht => (w t ht).symm))

theorem SlicesAt.diff_bound (b : SlicesAt f T v Φ σ B F) (p : τ ∈ Ioc 0 T)
    (q : s ∈ Ioc 0 T) :
    MemLp (fun x => F (s,x) - F (τ,x)) 2 ∧
    (∫ x, (F (s,x) - F (τ,x))^2) ≤ (2*B)^2 := by
  obtain ⟨i,r⟩ := b.bound s q
  obtain ⟨j,y⟩ := b.bound τ p
  refine ⟨i.sub j,?_⟩
  have v : (∫ x, (F (s,x) - F (τ,x))^2) ≤ ∫ x, 2*(F (s,x)^2 + F (τ,x)^2) :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((i.integrable_sq.add j.integrable_sq).const_mul 2)
      (ae_of_all _ fun x => by dsimp; nlinarith [sq_nonneg (F (s,x)+F (τ,x))])
  rw [integral_const_mul,integral_add i.integrable_sq j.integrable_sq] at v
  linarith


end KacLandau.Hierarchy.Bridge
end

import KacLandau.HierarchySliceContinuity

/-! # Continuity after square-root transport and the ordinary final trace -/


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

theorem SlicesAt.continuous (b : SlicesAt f T v Φ σ B F) (e : Interior γ T f a v Φ σ n)
    (h : Regular f a) (p : τ ∈ Ioc 0 T) (i : MemLp u 2)
    (s : ∀ᵐ x, (f τ).tensor n x = 0 → u x = 0) :
    ContinuousWithinAt (fun t => ∫ x, F (t,x) * u x) (Ioc 0 T) τ := by
  let V (t : ℝ) (x : Config n) := F (t,x) - F (τ,x)
  have r (g : Config n → ℝ) (j : MemLp g 2) (t) (ht : t ∈ Ioc 0 T) :
      (∫ x, V t x * g x) = (∫ x, F (t,x) * g x) - ∫ x, F (τ,x) * g x := by
    simp only [V,sub_mul]
    exact integral_sub ((b.bound t ht).1.integrable_mul j)
      ((b.bound τ p).1.integrable_mul j)
  have l : Tendsto (fun t => ∫ x, V t x * u x) (𝓝[Ioc 0 T] τ) (𝓝 0) := by
    refine weak_zero_of_separation (V := V)
      (eventually_mem_nhdsWithin.mono fun t ht => b.diff_bound p ht) i ?_
    intro w m j orth
    have z : ∀ᵐ x, 0 < (f τ).tensor n x → w x = 0 := by
      refine orthogonal_roots h p.1 m j ?_
      intro g prof c δ L dp dt lp lower
      obtain ⟨q,d⟩ := b.root_cont e h p g prof c dp dt lp lower
      apply orth _ q
      have y := d.tendsto.sub_const (∫ x, F (τ,x) * rootTest f g τ x)
      rw [sub_self] at y
      exact y.congr' (eventually_mem_nhdsWithin.mono fun t ht => (r _ q t ht).symm)
    rw [← integral_zero (Config n) ℝ (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [z,s] with x hx sx
    rcases (((f τ).tensor n).nonneg x).eq_or_lt with a'|a'
    · rw [sx a'.symm,mul_zero]
    rw [hx a',zero_mul]
  have y := l.add_const (∫ x, F (τ,x) * u x)
  rw [zero_add] at y
  exact y.congr' (eventually_mem_nhdsWithin.mono fun t ht => by rw [r u i t ht,sub_add_cancel])

theorem SlicesAt.terminal (b : SlicesAt f T v Φ σ B F) (e : Interior γ T f a v Φ σ n)
    (h : Regular f a) (p : 0 < T) (l : LocalLimit γ T f a v n) :
    (fun x => F (T,x)) =ᵐ[volume] 0 := by
  have tp : T ∈ Ioc 0 T := ⟨p,le_rfl⟩
  have z : ∀ᵐ x, 0 < (f T).tensor n x → F (T,x) = 0 := by
    refine orthogonal_roots h p (b.meas _ tp) (b.bound _ tp).1 ?_
    intro g m _ δ L dp dt lp lower
    obtain ⟨Y,_,_,eq,ac,_,k⟩ := b.products e g m dp dt le_rfl lp lower
    obtain ⟨Z,_,w⟩ := l.products g m dp dt lp lower
    have cy := ac.continuousOn
    rw [uIcc_of_le dt.le] at cy
    rw [k T ⟨dt,le_rfl⟩,w.unique cy eq (right_mem_Icc.mpr dt.le),Trace.version_end]
  filter_upwards [b.support _ tp,z] with x hx px
  exact (((f T).tensor n).nonneg x).eq_or_lt.elim (fun y => hx y.symm) px


end KacLandau.Hierarchy.Bridge
end

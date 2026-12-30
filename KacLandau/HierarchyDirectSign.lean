import KacLandau.HierarchyDirectTail

/-! # Lemma 4.5 from the diffusion estimate and exchange cancellation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}
open PhysicalProbe
variable {X K : ℝ → ℝ}

theorem differential (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ j, Rows.Joint (v j)) (b : Uniform f T v A) (sym : Identify.Symmetric f T v)
    (n : ℕ) (hn : 0 < n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      0 ≤ -levelEnergy f v n t / 2 - ∫ r in Ioc t T, interactions γ f a n (v n) v r := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    exact tail h info mom tp b.spatial m (b.cap (h.reference mom).toRegular m) sym
      (q.system h info mom tp m b) n

theorem projected (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ j, Rows.Joint (v j)) (b : Uniform f T v A) (sym : Identify.Symmetric f T v)
    {R : System f T n} (e : Exhaustive (positive_reference h mom) R)
    (l : LocalLimit γ T f a v n) (hn : 0 < n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun j => ∫ s in Ioc t T, (R.frames l j).differential s) atTop (𝓝 L) := by
  filter_upwards [differential q h info mom tp m b sym n hn,
    e.differential_limit l h info mom b.spatial m (b.cap (h.reference mom).toRegular m)]
    with t ht lt
  exact ⟨_,ht,lt⟩

theorem positive_levels (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ j, Rows.Joint (v j)) (b : Uniform f T v A) (sym : Identify.Symmetric f T v) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  have c := b.cap (h.reference mom).toRegular m
  exact vanish_of_tail h info mom tp b.spatial c fun n hn =>
    growth_of_differential h info mom tp b.spatial m c (differential q h info mom tp m b sym n hn)

theorem local_vanish (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ j, Rows.Joint (v j)) (b : Uniform f T v A) (sym : Identify.Symmetric f T v)
    (loc : ∀ j, 0 < j → LocalLimit γ T f a v j) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  refine vanish_of_sign h info mom tp b.spatial m (b.cap (h.reference mom).toRegular m) loc ?_
  intro n hn
  obtain ⟨R,⟨e⟩⟩ := exhaustion (positive_reference h mom) tp n
  refine ⟨R,⟨e⟩,?_⟩
  filter_upwards [projected q h info mom tp m b sym e (loc n hn) hn] with t ht ε hp
  obtain ⟨L,g,u⟩ := ht
  exact (u.eventually (le_mem_nhds ((neg_neg_of_pos hp).trans_le g))).frequently

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

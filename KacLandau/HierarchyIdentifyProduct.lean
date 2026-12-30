import KacLandau.HierarchyIdentifyRate
import KacLandau.HierarchyDirectSymmetry

/-! # Physical distributional equations from the finite-order limits -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem products (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r)) (sym : Symmetric f T v)
    (loc : ∀ j, 0 < j → LocalLimit γ T f a v j) :
    Physical.ProductEquation γ T f a v := by
  intro n η ξ ac diff off _ g m k
  obtain ⟨d,pd,o⟩ := off
  let δ := min d (T/2)
  have dp : 0 < δ := lt_min pd (half_pos tp)
  have dt : δ < T := (min_le_right _ _).trans_lt (half_lt_self tp)
  have y : ∀ t ≤ δ, η t = 0 ∧ ξ t = 0 := fun t ht => o t (ht.trans (min_le_left _ _))
  have p := positive_reference h mom
  let w : Packet (n+1) := ⟨g,m,k⟩
  let c := w.window p dp T
  have l := c.lower
  rw [show c.g = g from w.window_g p dp T] at l
  obtain ⟨Z,rate,trace⟩ := (loc (n+1) (Nat.succ_pos _)).products g m dp dt c.positive l
  have r := patch_rate h info mom tp sp me sym m k rate
  have z := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at z
  have j (t) : Trace.productPair v g t = ∫ x, v (n+1) t x * product g x := by
    rw [Trace.productPair,PDF.expect]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  refine Physical.ramps_congr (cut_ramps trace ac diff y) ?_ ?_
  · exact ae_of_all _ fun t => by simp only [j,mul_assoc,integral_const_mul]
  filter_upwards [z,r,sp (n+1)] with t ht rt st
  have a := lift_slice f (v (n+1)) t ((me _).at_time ht.1) st
  rw [j,action_local p ht.1 (h.spatial ht.1) a (product_smooth _ m) (prod_compact k)]
  rcases le_total t δ with u|u
  · simp [(y t u).1]
  rw [rt ⟨u,ht.2⟩,productRate]
  unfold quotient
  ring

theorem identified (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (sym : Symmetric f T v) (loc : ∀ j, 0 < j → LocalLimit γ T f a v j) :
    Physical.Distributional γ T f a v :=
  (products h info mom tp sp me sym loc).distributional h info mom tp sp me cap

end KacLandau.Hierarchy.Exchange.Identify
end

import KacLandau.HierarchyIdentifyPoint
import KacLandau.HierarchyIdentifyIterate

/-! # The mixed row retaining the differentiated velocity -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem keep_integral (h : Positive f a) (ht : 0 < t) (s : Spatial γ (f t).val)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (i : Fin (n+1)) (me : Measurable u) (j : MemLp u 2 (law (n+1) (f t).prob))
    (a : Integrable (fun z => rightVal (u ∘ place i) z * kernel γ (f t) g i z) (measure (f t) n)) :
    (∫ z, rightVal (u ∘ place i) z * kernel γ (f t) g i z ∂measure (f t) n) =
      ∫ x, u x * point γ (f t) (product g).val i x := by
  have d := point_reg s (product_smooth _ m) (prod_compact k) i
  obtain ⟨l,y⟩ := raw_int h ht (lift_slice f (fun _ => u) t me j) d.1 d.2
  rw [← y,← mp_int ((place_mp (f t) i).comp (mp_insert (f t).prob n)) l,right_iter a]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [rightVal,Function.comp_apply,place_insert,integral_const_mul,
    diagonal (h.pos _ ht) s m k,mul_div_assoc]

end KacLandau.Hierarchy.Exchange.Identify
end

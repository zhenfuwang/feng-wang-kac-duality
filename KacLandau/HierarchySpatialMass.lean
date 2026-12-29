import KacLandau.HierarchySpatialKernel
import KacLandau.HierarchySpatialAngle

/-! # Cancellation for the three families of spatial densities -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem resample_zero (he : Function.Injective e) (hp : G p = P) (out : p ∉ u)
    {V : Config R → ℝ} (j : Integrable V (product G).prob)
    (z : ∀ᵐ x ∂(product G).prob,
      (∫ y, V (splice {p}ᶜ x y) ∂law R P.prob) = 0) :
    (∫ x, V x * view P W e u x ∂(product G).prob) = 0 := by
  have m := mp_mix G P {p}ᶜ
  have d : mix G {p}ᶜ P = G := by
    funext r
    by_cases hr : r = p <;> simp [mix,hr,hp]
  rw [d] at m
  have b (x y) : view P W e u (splice {p}ᶜ x y) = view P W e u x := by
    apply view_congr he
    intro i hi
    simp [splice,ne_of_mem_of_not_mem hi out]
  have l := (view P W e u).mul j
  have w := m.integrable_comp_of_integrable l
  simp only [Function.comp_def] at w
  rw [← mp_int m l,integral_prod _ w]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [z] with x hx
  simp only [b,integral_mul_const,hx,zero_mul,Pi.zero_apply]

def weightAt (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ) (G : Factors R)
    (p q : Fin R) : Kind R → Config R → ℝ
  | .edge i j => edgeAction γ (product G).val i j
  | .kernel => fun x => product G x * directedKernel γ P a (x p,x q)
  | .score => fun x => product G x * score P a (x p)

def entries (D : Kind R → Config R → ℝ) (P : PDF Velocity) (W : Test (Config N))
    (e : Fin R → Fin N) : Data R := fun l u => pair (D l) (view P W e u)

variable (h : Reference γ f a) (ht : 0 < t) (lo : -3 ≤ γ) (up : γ ≤ 1)
    (hp : G p = f t) (hq : G q = f t) (d : p ≠ q)
    (m : ∀ r, Profile (G r).val)
include h ht lo up hp hq d m

theorem weight_int (l : Kind R) : Integrable (weightAt γ (f t) (a t) G p q l) := by
  cases l with
  | edge i j => exact (product_domain _ m lo up).edge_integrable (product_smooth _ m) i j
  | kernel =>
    simp only [weightAt, ← PDF.expect_int]
    simpa only [Function.comp_def] using (double_mp hp hq d).integrable_comp_of_integrable (kernel_int h ht lo up)
  | score =>
    simp only [weightAt, ← PDF.expect_int]
    simpa only [Function.comp_def] using (single_mp hp).integrable_comp_of_integrable (score_int h ht)

set_option maxHeartbeats 600000 in
theorem cancellation (he : Function.Injective e) :
    Rows.Centered p q (entries (weightAt γ (f t) (a t) G p q) (f t) W e) := by
  have k : Integrable (fun x : Config R => directedKernel γ (f t) (a t) (x p,x q))
      (product G).prob := by simpa only [Function.comp_def] using (double_mp hp hq d).integrable_comp_of_integrable (kernel_int h ht lo up)
  refine ⟨fun i u => ?_,fun i j u hi hj => edge_vanish he hi hj m lo up,
    fun u a' => ?_,fun u b' => ?_,fun u a' => ?_⟩
  · simp [entries,weightAt,pair,edgeAction,pairOp,contract,dot]
  · simp only [entries,weightAt,pair,mul_assoc,← PDF.expect]
    refine resample_zero he hp a' k ?_
    filter_upwards [(single_mp hq).quasiMeasurePreserving.ae (h.directed_cancellation ht)]
      with x hx
    simp [splice,Ne.symm d]
    exact (mp_int (mp_eval (f t).prob p) hx.2.1).trans hx.2.2.2
  · simp only [entries,weightAt,pair,mul_assoc,← PDF.expect]
    refine resample_zero he hq b' k ?_
    filter_upwards [(single_mp hp).quasiMeasurePreserving.ae (h.directed_cancellation ht)]
      with x hx
    simp [splice,d]
    exact (mp_int (mp_eval (f t).prob q) hx.1).trans hx.2.2.1
  simp only [entries,weightAt,pair,mul_assoc,← PDF.expect]
  refine resample_zero he hp a' ((single_mp hp).integrable_comp_of_integrable (score_int h ht)) ?_
  refine ae_of_all _ fun x => ?_
  simp only [splice,mem_compl,mem_singleton,not_true_eq_false,↓reduceIte]
  rw [mp_int (mp_eval (f t).prob p) (score_int h ht),PDF.expect,
    integral_congr_ae (ae_of_all _ (h.supp ht)),h.zero_mass ht]

end KacLandau.Hierarchy.SpatialRows
end

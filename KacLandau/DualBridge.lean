import KacLandau.Moving
import KacLandau.Density
import KacLandau.Contiguity

/-! # Testing a product density along the limiting scheme -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
  {n : ℕ} {S : Scheme (Fin n → X)} {T : ℝ} {f : ℝ → PDF X}
  {V : ℝ → X × X → ℝ} {u : ℝ → X → ℝ} {P : PDF (Fin n → X)}

def tensorCurve (n : ℕ) (f : ℝ → PDF X) (t : ℝ) : (Fin n → X) → ℝ :=
  (f t).tensor n |>.val

structure ProductFlow (S : Scheme (Fin n → X)) (T : ℝ) (f : ℝ → PDF X)
    (a d : ℝ → (Fin n → X) → ℝ) : Prop where
  cont : L1ContinuousOn (tensorCurve n f) (Icc 0 T)
  valid : ∀ t ∈ Ioo 0 T, S.Valid (tensorCurve n f t) (d t)
  int : ∀ t ∈ Ioo 0 T, Integrable (a t)
  diff : ∀ t ∈ Ioo 0 T, L1DerivAt (tensorCurve n f) (a t) t

theorem prod_eq (g : PDF X) (w : Test (Fin n → X)) :
    pair (g.tensor n).val w = ∫ x, w x ∂law n g.prob :=
  ((g.tensor n).expect w.val).symm.trans (by rw [PDF.prob_tensor])

theorem prod_defect_eq (g : PDF X) {D q : (Fin n → X) → ℝ}
    (e : ∀ᵐ x, q x = g.tensor n x * D x) (w : Test (Fin n → X)) :
    pair q w = ∫ x, D x * w x ∂law n g.prob := by
  rw [← PDF.prob_tensor,(g.tensor n).expect]
  refine integral_congr_ae (e.mono fun x hx => ?_)
  exact (congrArg (· * w x) hx).trans (mul_assoc _ _ _)

theorem ProductFlow.trace {a d : ℝ → (Fin n → X) → ℝ}
    (q : ProductFlow S T f a d) (h : S.Dense)
    (e : ∀ᵐ t, t ∈ Ioo 0 T → ∀ᵐ x, a t x - d t x =
      (f t).tensor n x * defect (V t) (u t) x)
    (w : Test (Fin n → X))
    (ini : S.value (tensorCurve n f 0) w T = ∫ x, w x ∂P.prob) :
    DualTrace T (fun t => (f t).prob) V u P.prob w
      (S.backward T (tensorCurve n f) w) := by
  have i (t) : Integrable (tensorCurve n f t) := ((f t).tensor n).int
  have g (t) (ht : t ∈ Ioo 0 T) :=
    h.backward_deriv w i ht.2 (q.int t ht) (q.diff t ht) (q.valid t ht)
  refine ⟨?_,?_,h.backward_cont w i q.cont,?_,fun t ht => (g t ht).differentiableAt,?_⟩
  · rw [Scheme.backward,sub_zero,ini]
  · rw [Scheme.backward,sub_self,S.zero (i T)]
    exact prod_eq _ _
  · exact fun t _ => S.positive (i t) ((f t).tensor n).nonneg w _
  · filter_upwards [e] with t et ht
    rw [(g t ht).deriv]
    refine dualAt_of_limit (l := subnet) (fun m => S.atTime m (T-t) w) ?_ ?_
    · exact (S.limit (i t) w (T-t)).congr (fun _ => prod_eq _ _)
    · exact (S.limit ((q.int t ht).sub (q.valid t ht).int') w (T-t)).congr
        (fun _ => prod_defect_eq _ (et ht) _)

end KacLandau
end

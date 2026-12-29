import KacLandau.PolynomialOrbit
import KacLandau.Trace

/-! # Uniqueness of the localized moment system -/

noncomputable section
open MeasureTheory Finset Set
namespace KacLandau.MaxwellMolecules

variable {J : Type} [Fintype J] {T : ℝ}

theorem linear_zero (M : J → J → ℝ) (y : J → ℝ → ℝ)
    (z : ∀ i, y i 0 = 0) (c : ∀ i, ContinuousOn (y i) (Icc 0 T))
    (d : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (y i) (∑ j, M i j * y j t) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : J) : y i t = 0 := by
  let E (s : ℝ) := ∑ j, (y j s)^2
  let A := ∑ i, ∑ j, 2 * |M i j|
  have de (s) (hs : s ∈ Ioo 0 t) :
      HasDerivAt E (∑ i, 2 * y i s * (∑ j, M i j * y j s)) s := by
    refine HasDerivAt.fun_sum (A := fun i s => (y i s)^2) fun j _ => ?_
    simpa using! (d s ⟨hs.1,hs.2.trans_le ht.2⟩ j).pow 2
  have r (s) (j) : (y j s)^2 ≤ E s :=
    single_le_sum (f := fun k => (y k s)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have b (s) (hs : s ∈ Ioo 0 t) : deriv E s ≤ A * E s := by
    rw [(de s hs).deriv]
    unfold A
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have q := mul_le_mul_of_nonneg_left
      (show 2 * |y j s| * |y k s| ≤ 2 * E s by
        nlinarith [r s j,r s k,sq_abs (y j s),sq_abs (y k s),
          sq_nonneg (|y j s| - |y k s|)]) (abs_nonneg (M j k))
    refine (le_abs_self _).trans ?_
    simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  have ce : ContinuousOn E (Icc 0 t) :=
    continuousOn_finsetSum _ (f := fun j s => (y j s)^2)
      fun j _ => ((c j).mono (Icc_subset_Icc_right ht.2)).pow _
  have k := exp_bound ht.1 ce (fun s hs => (de s hs).differentiableAt) b
  rw [show E 0 = 0 by simp [E,z],mul_zero] at k
  exact sq_eq_zero_iff.mp (le_antisymm ((r t i).trans k) (sq_nonneg _))

variable {n : ℕ} {F G : ℝ → PDF (Config n)} {P : PDF (Config n)}
    {I : Type} [Fintype I] [DecidableEq I] (u : I → Index n) (k : ℕ)

def avg (F : ℝ → PDF (Config n)) (s : ℝ) := ∫ x, test u k x ∂(F s).prob

theorem dynamics (h : BoundedWeak (landauMaster 0 n) T P F) :
    ContinuousOn (avg u k F) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (avg u k F) (∑ v, matrix u v * avg v k F s) s := by
  obtain ⟨c,d⟩ := h.equation _ (test_smooth u k) (test_compact u k)
  refine ⟨c,fun s hs => ?_⟩
  have e := (d s hs).2
  have m (v : I → Index n) : Integrable (fun x => matrix u v * test v k x) (F s).prob :=
    ((cb_of_compact (test_smooth v k) (test_compact v k)).integrable _).const_mul _
  rw [show landauMaster 0 n (test u k) = _ from funext (closed u k),
    integral_finsetSum _ (fun v _ => m v)] at e
  simpa only [integral_const_mul,avg] using! e

theorem same_mono (h : BoundedWeak (landauMaster 0 n) T P F)
    (g : BoundedWeak (landauMaster 0 n) T P G) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ x, test u k x ∂(F t).prob) = ∫ x, test u k x ∂(G t).prob := by
  let y (v : I → Index n) (s : ℝ) := avg v k F s - avg v k G s
  refine sub_eq_zero.mp (linear_zero matrix y ?_ ?_ ?_ t ht u)
  · intro v
    simp [y,avg,h.initial,g.initial]
  · exact fun v => (dynamics v k h).1.sub (dynamics v k g).1
  · intro s hs v
    simpa only [y,mul_sub,sum_sub_distrib] using!
      ((dynamics v k h).2 s hs).sub ((dynamics v k g).2 s hs)

end KacLandau.MaxwellMolecules
end

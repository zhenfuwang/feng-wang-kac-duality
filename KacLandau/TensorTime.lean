import KacLandau.DualBridge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Continuity at the initial time and the tensor product rule in L¹ -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasureSpace X]

theorem PDF.overlap (P Q : PDF X) :
    (∫ x, min (P x) (Q x)) = 1 - lOne (P.val - Q.val) / 2 := by
  have i : Integrable (fun x => min (P x) (Q x)) := P.int.inf Q.int
  have e (x) : |P x - Q x| = P x + Q x - 2 * min (P x) (Q x) := by
    rcases le_total (P x) (Q x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  simp only [lOne,Pi.sub_apply,e]
  erw [integral_sub (P.int.add Q.int) (i.const_mul 2),integral_const_mul,
    integral_add P.int Q.int,P.mass,Q.mass]
  ring

theorem PDF.tensor_lOne [SigmaFinite (volume : Measure X)] (P Q : PDF X) (n : ℕ) :
    lOne ((P.tensor n).val - (Q.tensor n).val) ≤
      2 * (1 - (1 - lOne (P.val - Q.val) / 2)^n) := by
  have i : Integrable (fun x => min (P x) (Q x)) := P.int.inf Q.int
  have k : Integrable (fun x : Fin n → X => ∏ j, min (P (x j)) (Q (x j))) :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ x => min (P x) (Q x)) fun _ => i
  have j : Integrable (fun x => min (P.tensor n x) (Q.tensor n x)) :=
    (P.tensor n).int.inf (Q.tensor n).int
  have e := integral_mono k j fun x => le_min
    (prod_le_prod (fun _ _ => le_min (P.nonneg _) (Q.nonneg _)) (fun _ _ => min_le_left _ _))
    (prod_le_prod (fun _ _ => le_min (P.nonneg _) (Q.nonneg _)) (fun _ _ => min_le_right _ _))
  rw [(P.tensor n).overlap,volume_pi,integral_fintype_prod_eq_pow (fun x => min (P x) (Q x)),
    Fintype.card_fin,P.overlap] at e
  linarith

theorem tensor_cont [SigmaFinite (volume : Measure X)] {f : ℝ → PDF X} {I : Set ℝ}
    (h : L1ContinuousOn (fun t => (f t).val) I) (n : ℕ) :
    L1ContinuousOn (tensorCurve n f) I := by
  intro t ht
  have k := (((((h t ht).div_const 2).const_sub 1).pow n).const_sub 1).const_mul 2
  simp only [zero_div,sub_zero,one_pow,sub_self,mul_zero] at k
  exact squeeze_zero (fun _ => lOne_nn _) (fun s => (f s).tensor_lOne (f t) n) k

def tensorDot (n : ℕ) (g a : X → ℝ) (x : Fin n → X) :=
  ∑ i, (∏ j ∈ univ.erase i, g (x j)) * a (x i)

theorem hasDeriv_tensor [SigmaFinite (volume : Measure X)]
    {f : ℝ → PDF X} {t : ℝ} {a : X → ℝ}
    (h : ∀ v, HasDerivAt (fun s => f s v) (a v) t) (n : ℕ) (x : Fin n → X) :
    HasDerivAt (fun s => tensorCurve n f s x) (tensorDot n (f t).val a x) t := by
  exact HasDerivAt.fun_finsetProd (f := fun i s => f s (x i)) (f' := fun i => a (x i))
    (u := univ) (fun i _ => h (x i))

theorem lOne_deriv_of_bound {p d : ℝ → X → ℝ} {t : ℝ} {I : Set ℝ}
    (i : ∀ s, Integrable (p s)) (j : Integrable (d t))
    (ht : I ∈ 𝓝 t) (hc : Convex ℝ I)
    (h : ∀ s ∈ I, ∀ x, HasDerivAt (fun r => p r x) (d s x) s)
    {B : X → ℝ} (b : Integrable B) (k : ∀ s ∈ I, ∀ x, |d s x| ≤ B x) :
    L1DerivAt p (d t) t := by
  have mt := mem_of_mem_nhds ht
  unfold L1DerivAt lOne
  rw [← integral_zero X ℝ]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun s => ((((i s).sub (i t)).smul _).sub j).abs.1) ?_ (b.add b) ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with s hs hsi
    refine ae_of_all _ fun x => ?_
    have l := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (h u hu x).hasDerivWithinAt)
      (fun u hu => (Real.norm_eq_abs _).le.trans (k u hu x)) mt hsi
    simp only [Real.norm_eq_abs] at l
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_abs,Pi.add_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ (k t mt x))
    rw [abs_mul,abs_inv,inv_mul_eq_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hs)))).mpr l
  · refine ae_of_all _ fun x => ?_
    have y := ((hasDerivAt_iff_tendsto_slope.mp (h t mt x)).sub_const (d t x)).abs
    simpa only [slope_def_field,sub_self,abs_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      inv_mul_eq_div] using y

section
variable [SigmaFinite (volume : Measure X)]

omit [MeasureSpace X] [SigmaFinite (volume : Measure X)] in
theorem tensorDot_bound {g a K : X → ℝ} (b : ∀ y, |g y| ≤ K y)
    (c : ∀ y, |a y| ≤ K y) (n : ℕ) (x : Fin n → X) :
    |tensorDot n g a x| ≤ n * ∏ j, K (x j) := by
  unfold tensorDot
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (∏ j, K (x j)) ?_).trans_eq
    (by rw [card_univ,Fintype.card_fin,nsmul_eq_mul]))
  intro i hi
  rw [abs_mul,abs_prod,← prod_erase_mul _ _ hi]
  exact mul_le_mul (prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => b _))
    (c _) (abs_nonneg _) (prod_nonneg fun _ _ => (abs_nonneg _).trans (b _))

theorem tensor_deriv {f : ℝ → PDF X} {a : ℝ → X → ℝ} {t : ℝ} {I : Set ℝ}
    (ht : I ∈ 𝓝 t) (hc : Convex ℝ I)
    (d : ∀ s ∈ I, ∀ x, HasDerivAt (fun r => f r x) (a s x) s)
    (m : Measurable (a t)) {K : X → ℝ} (i : Integrable K)
    (b : ∀ s ∈ I, ∀ x, |f s x| ≤ K x) (c : ∀ s ∈ I, ∀ x, |a s x| ≤ K x)
    (n : ℕ) :
    Integrable (tensorDot n (f t).val (a t)) ∧
      L1DerivAt (tensorCurve n f) (tensorDot n (f t).val (a t)) t := by
  have j : Integrable (fun x : Fin n → X => n * ∏ k, K (x k)) :=
    (Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => K)
      (fun _ => i)).const_mul _
  have u (s : ℝ) (hs : s ∈ I) := tensorDot_bound (b s hs) (c s hs) n
  have y : Measurable (tensorDot n (f t).val (a t)) := by
    unfold tensorDot
    exact Finset.measurable_fun_sum _ fun k _ =>
      (Finset.measurable_fun_prod _ fun l _ =>
        (f t).meas.comp (measurable_pi_apply l)).mul (m.comp (measurable_pi_apply k))
  have z : Integrable (tensorDot n (f t).val (a t)) :=
    j.mono' y.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).le.trans (u t (mem_of_mem_nhds ht) x))
  exact ⟨z,lOne_deriv_of_bound (p := tensorCurve n f)
    (d := fun s => tensorDot n (f s).val (a s)) (fun s => ((f s).tensor n).int)
    z ht hc (fun s hs => hasDeriv_tensor (d s hs) n) j u⟩

end

end KacLandau
end

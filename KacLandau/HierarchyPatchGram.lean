import KacLandau.HierarchyPatchVolterra

/-! # The Gram matrix of moving product tests

The derivatives of the reciprocal tensor do not require positivity
away from the test. On the positive cylinder a fixed one-particle
bound for the time derivative controls every entry of the Gram matrix.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge

structure Window (f : Curve) (δ T : ℝ) (n : ℕ) where
  g : Factors n
  profile : ∀ i, Profile (g i).val
  L : ℝ
  positive : 0 < L
  lower : ∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x

variable {δ T t : ℝ} {n : ℕ} {f : Curve} {a : ScalarField}

theorem tensorDot_uniform (h : Regular f a) (dp : 0 < δ) (T : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc δ T, ∀ x, |tensorDot n (f t).val (a t) x| ≤ C := by
  obtain ⟨A,ap,b⟩ := h.rap.bound 0 δ dp T
  obtain ⟨D,r,u⟩ := h.dt.bound 0 δ dp T
  simp only [pow_zero,div_one,Real.norm_eq_abs] at b u
  refine ⟨n * (A+D)^n,by positivity,fun t ht x => ?_⟩
  simpa using tensorDot_bound (g := (f t).val) (a := a t) (K := fun _ => A+D)
    (fun v => (b t ht v).trans (le_add_of_nonneg_right r))
    (fun v => (u t ht v).trans (le_add_of_nonneg_left ap)) n x

namespace Window
variable (u w : Window f δ T n)

def test (t : ℝ) (x : Config n) := product u.g x / (f t).tensor n x

theorem meas (t : ℝ) : Measurable (u.test t) :=
  (product u.g).meas.div ((f t).tensor n).meas

theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc δ T, ∀ x, |u.test t x| ≤ C := by
  obtain ⟨A,ap,b⟩ := prefix_product_jet u.g u.profile le_rfl
  refine ⟨A/u.L,div_nonneg ap u.positive.le,fun t ht x => ?_⟩
  rw [test,abs_div,abs_of_nonneg (((f t).tensor n).nonneg _)]
  by_cases e : product u.g x = 0
  · rw [e,abs_zero,zero_div]
    exact div_nonneg ap u.positive.le
  exact div_le_div₀ ap (b x).val u.positive (u.lower t ht x e)

theorem lp (ht : t ∈ Icc δ T) : MemLp (u.test t) 2 (law n (f t).prob) := by
  obtain ⟨C,_,b⟩ := u.bound
  exact MemLp.of_bound (u.meas _).aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b _ ht x))

theorem cancel (ht : t ∈ Icc δ T) (x : Config n) :
    u.test t x * (f t).tensor n x = product u.g x :=
  quotient_mul u.positive (u.lower t ht) x

def entry (t : ℝ) (x : Config n) :=
  product u.g x * product w.g x / (f t).tensor n x

def entryRate (a : ScalarField) (t : ℝ) (x : Config n) :=
  -(tensorDot n (f t).val (a t) x * (u.test t x * w.test t x))

def gram (t : ℝ) := ∫ x, entry u w t x

theorem entry_integrable (ht : t ∈ Icc δ T) : Integrable (entry u w t) := by
  obtain ⟨C,_,b⟩ := w.bound
  have i := (product u.g).int.mul_bdd (w.meas t).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b _ ht x))
  unfold entry
  simp only [mul_div_assoc]
  exact i

theorem gram_comm (t : ℝ) : gram u w t = gram w u t := by
  unfold gram entry
  simp only [mul_comm (product u.g _)]

theorem gram_eq (t : ℝ) :
    gram u w t = ∫ x, u.test t x * w.test t x ∂law n (f t).prob := by
  rw [← PDF.prob_tensor,PDF.expect,gram]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [entry,test]
  by_cases e : (f t).tensor n x = 0
  · simp only [e,div_zero,zero_mul]
  field_simp

theorem entry_deriv (h : Regular f a) (dp : 0 < δ) (ht : t ∈ Icc δ T) (x : Config n) :
    HasDerivAt (fun s => entry u w s x) (entryRate u w a t x) t := by
  by_cases e : product u.g x = 0
  · simp only [entry,entryRate,test,e,zero_mul,zero_div,mul_zero,neg_zero]
    exact hasDerivAt_const _ _
  have j : HasDerivAt (fun s => (f s).tensor n x) (tensorDot n (f t).val (a t) x) t :=
    hasDeriv_tensor (h.deriv t (dp.trans_le ht.1)) n x
  have ne := (u.positive.trans_le (u.lower t ht x e)).ne'
  refine ((hasDerivAt_const t (product u.g x * product w.g x)).fun_div j ne).congr_deriv ?_
  unfold entryRate test
  ring

theorem entry_bound (h : Regular f a) (dp : 0 < δ) :
    ∃ H : Config n → ℝ, Integrable H ∧
      ∀ t ∈ Icc δ T, ∀ x, ‖entryRate u w a t x‖ ≤ H x := by
  obtain ⟨C,cp,b⟩ := tensorDot_uniform h dp T n
  obtain ⟨K,kp,d⟩ := u.bound
  refine ⟨fun x => C * (K * (product w.g x / w.L)),
    (((product w.g).int.div_const _).const_mul _).const_mul _,fun t ht x => ?_⟩
  rw [entryRate,norm_neg,Real.norm_eq_abs,abs_mul,abs_mul]
  refine mul_le_mul (b t ht x) (mul_le_mul (d t ht x) ?_ (abs_nonneg _) kp)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) cp
  rw [test,abs_div,abs_of_nonneg ((product w.g).nonneg x),abs_of_nonneg (((f t).tensor n).nonneg _)]
  by_cases e : product w.g x = 0
  · simp [e]
  exact div_le_div₀ ((product w.g).nonneg x) le_rfl w.positive (w.lower t ht x e)

theorem gram_ac (h : Regular f a) (dp : 0 < δ) (dt : δ < T) :
    AbsolutelyContinuousOnInterval (gram u w) δ T := by
  obtain ⟨H,i,b⟩ := entry_bound u w h dp
  let M := ∫ x, H x
  have mp : 0 ≤ M := integral_nonneg fun x =>
    (norm_nonneg _).trans (b T (right_mem_Icc.mpr dt.le) x)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨M,mp⟩)
  rw [uIcc_of_le dt.le]
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro s hs t ht
  change ‖(∫ x, entry u w s x) - ∫ x, entry u w t x‖ ≤ (∫ x, H x) * ‖s-t‖
  rw [← integral_sub (entry_integrable u w hs) (entry_integrable u w ht),← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const _) (ae_of_all _ fun x => ?_)
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (entry_deriv u w h dp hr x).hasDerivWithinAt) (fun r hr => b r hr x) ht hs

theorem gram_deriv (h : Regular f a) (dp : 0 < δ) (ht : t ∈ Ioo δ T) :
    HasDerivAt (gram u w) (-weightVariation (f t) (a t) (u.test t) (w.test t)) t := by
  obtain ⟨H,i,b⟩ := entry_bound u w h dp
  have j := (h.tensor (dp.trans ht.1) n).1
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := entry u w) (F' := entryRate u w a) (Icc_mem_nhds ht.1 ht.2)
    ((eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)).mono fun _ hx =>
      (entry_integrable u w hx).aestronglyMeasurable)
    (entry_integrable u w (Ioo_subset_Icc_self ht))
    (j.aestronglyMeasurable.mul (((u.meas t).mul (w.meas t)).aestronglyMeasurable)).neg
    (ae_of_all _ fun x r hr => b r hr x) i (ae_of_all _ fun x _ hr => entry_deriv u w h dp hr x)
  have m := k.2
  simp only [entryRate,integral_neg] at m
  exact m

end Window
end KacLandau.Hierarchy.Bridge
end

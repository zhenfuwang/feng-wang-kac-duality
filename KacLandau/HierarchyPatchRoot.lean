import KacLandau.HierarchyPatchTerminal

/-! # Product tests in the fixed Lebesgue Hilbert space

On a positive cylinder the product density divided by the square root
of the moving tensor converges strongly in spatial L². This accounts for
the varying reference law when testing an essential limit.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {T δ L M : ℝ} {n : ℕ} {g : Factors n} {f : Curve} {a : ScalarField}
    {v : Levels}

def rootTest (f : Curve) (g : Factors n) (t : ℝ) (x : Config n) :=
  product g x / √((f t).tensor n x)

theorem rootTest_meas (f : Curve) (g : Factors n) (t : ℝ) : Measurable (rootTest f g t) :=
  (product g).meas.div ((f t).tensor n).meas.sqrt

theorem rootTest_bound {t : ℝ} (h : ∀ x, product g x ≤ M * (f t).tensor n x) (x : Config n) :
    rootTest f g t x ^ 2 ≤ M * product g x := by
  rw [rootTest,div_pow,Real.sq_sqrt (((f t).tensor n).nonneg _)]
  rcases (((f t).tensor n).nonneg x).eq_or_lt with e|e
  · have y := h x
    rw [← e,mul_zero] at y
    rw [← e,le_antisymm y ((product g).nonneg _),div_zero,mul_zero]
  rw [div_le_iff₀ e,sq,mul_right_comm M]
  exact mul_le_mul_of_nonneg_right (h x) ((product g).nonneg _)

theorem rootTest_l2 {t : ℝ} (h : ∀ x, product g x ≤ M * (f t).tensor n x) :
    MemLp (rootTest f g t) 2 := by
  have m := rootTest_meas f g t
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    (((product g).int.const_mul M).mono' (m.pow_const 2).aestronglyMeasurable ?_)
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (rootTest_bound h x)

theorem rootTest_tendsto {r : ℝ} {l : Filter ℝ} [l.IsCountablyGenerated] (h : Regular f a) (p : 0 < T)
    (d : l ≤ 𝓝 T) (i : T ∈ Icc δ r) (near : ∀ᶠ t in l, t ∈ Icc δ r)
    (dp : ∀ t ∈ Icc δ r, ∀ x, product g x ≤ M * (f t).tensor n x) :
    Tendsto (fun t => ∫ x, (rootTest f g T x - rootTest f g t x)^2) l (𝓝 0) := by
  have u := dp T i
  rw [← integral_zero (Config n) ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (4*M) * product g x)
    (.of_forall fun t => (((rootTest_meas f g T).sub (rootTest_meas f g t)).pow_const 2).aestronglyMeasurable)
    ?_ ((product g).int.const_mul _) ?_
  · filter_upwards [near] with t ht
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [rootTest_bound u x,rootTest_bound (dp t ht) x,
      sq_nonneg (rootTest f g T x + rootTest f g t x)]
  refine ae_of_all _ fun x => ?_
  by_cases e : product g x = 0
  · simp [rootTest,e]
    exact tendsto_const_nhds
  have ne : (f T).tensor n x ≠ 0 := by
    intro eq
    have w := u x
    rw [eq,mul_zero] at w
    exact e (le_antisymm w ((product g).nonneg _))
  have c : ContinuousAt (fun t => (f t).tensor n x) T := by
    have j : ContinuousAt (fun t => (t,x)) T := (continuous_id.prodMk continuous_const).continuousAt
    exact (Trace.tensor_joint h p x).tendsto.comp j.tendsto
  have q : ContinuousAt (fun t => rootTest f g t x) T :=
    continuousAt_const.div c.sqrt (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (((f T).tensor n).nonneg _) (Ne.symm ne))).ne'
  simpa only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
    (((q.tendsto.mono_left d).const_sub
      (rootTest f g T x)).pow 2)

theorem rootTest_strong (h : Regular f a) (p : 0 < T) (dt : δ < T)
    (dp : ∀ t ∈ Icc δ T, ∀ x, product g x ≤ M * (f t).tensor n x) :
    Tendsto (fun t => ∫ x, (rootTest f g T x - rootTest f g t x)^2) (𝓝[<] T) (𝓝 0) :=
  rootTest_tendsto h p nhdsWithin_le_nhds (right_mem_Icc.mpr dt.le) (near_terminal dt) dp

def spatialLift (f : Curve) (v : Levels) (n : ℕ) (t : ℝ) (x : Config n) :=
  lift f (v n) (t,x)

theorem spatialLift_bound (b : bounded f T v) (p : 0 < T) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in terminalFilter T, MemLp (spatialLift f v n t) 2 ∧
      (∫ x, spatialLift f v n t x ^ 2) ≤ C^2 := by
  obtain ⟨C,j⟩ := b n
  exact ⟨C,(j.slices.and j.bound).filter_mono (terminalFilter_le p)⟩

theorem essential_root_test {Z : ℝ → ℝ} (h : Regular f a) (p : 0 < T)
    (b : bounded f T v) (m : ∀ i, Profile (g i).val) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x)
    (e : WeakTrace δ T (Trace.productPair v g) Z) :
    MemLp (rootTest f g T) 2 ∧
    Tendsto (fun t => ∫ x, spatialLift f v n t x * rootTest f g T x)
      (terminalFilter T) (𝓝 0) := by
  obtain ⟨M,d⟩ := patch_domination g m lp lower
  obtain ⟨C,k⟩ := spatialLift_bound b p n
  have j := rootTest_l2 (d T (right_mem_Icc.mpr e.lt.le))
  have near : ∀ᶠ t in terminalFilter T, t ∈ Icc δ T :=
    (near_terminal e.lt).filter_mono inf_le_left
  refine ⟨j,moving_test k (near.mono fun t ht => rootTest_l2 (d t ht)) j
    ((rootTest_strong h p e.lt d).mono_left inf_le_left) (e.essential.congr' ?_)⟩
  filter_upwards [near] with t ht
  rw [Trace.productPair,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [spatialLift,lift,rootTest]
  by_cases r : product g x = 0
  · simp [r]
  have ne := (Real.sqrt_pos.mpr (lp.trans_le (lower t ht x r))).ne'
  field_simp

end KacLandau.Hierarchy.Bridge
end

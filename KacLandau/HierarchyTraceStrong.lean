import KacLandau.HierarchyTraceFinal

/-!
# Strong time regularity and identification at the right endpoint

Continuity of frozen tests suffices for strong convergence in the
moving weighted L² space. A product density dominated by the moving
density need only satisfy this comparison near T. Thus for these
spatial tests continuity of the unweighted pairing follows from the
energy calculation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {T γ s b δ : ℝ} {f : Curve} {C : Levels} {n : ℕ} {a : ScalarField}
    {D : ℕ → ℝ → ℝ → ℝ}

def gap (f : Curve) (C : Levels) (n : ℕ) (s t : ℝ) :=
  ∫ x, (C n t x - C n s x)^2 ∂law n (f t).prob

theorem Frozen.gap_eq (u : Frozen T f C D) (n : ℕ)
    (hs : s ∈ Icc 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    gap f C n s t = levelEnergy f C n t - touch f C n s t := by
  have i := u.spatial n t ht t ht
  have j := u.spatial n s hs t ht
  have k : Integrable (fun x => C n t x * C n s x) (law n (f t).prob) := i.integrable_mul j
  unfold gap touch testPair levelEnergy normSq
  rw [← integral_const_mul,← integral_sub (k.const_mul _) j.integrable_sq,
    ← integral_sub i.integrable_sq ((k.const_mul _).sub' j.integrable_sq)]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem Frozen.strong (u : Frozen T f C D) (p : 0 < T) (n : ℕ) (hs : s ∈ Icc 0 T) :
    Tendsto (gap f C n s) (𝓝[Icc 0 T] s) (𝓝 0) := by
  have c := (u.absolute p n).continuousOn
  rw [uIcc_of_le p.le] at c
  have d := (c s hs).tendsto.sub (u.continuous n s hs s hs).tendsto
  rw [touch_self,sub_self] at d
  exact d.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (u.gap_eq _ hs ht).symm)

theorem Integrated.strong (u : Integrated γ T f a C) (h : Regular f a)
    (p : 0 < T) (n : ℕ) (hs : s ∈ Icc 0 T) :
    Tendsto (gap f C n s) (𝓝[Icc 0 T] s) (𝓝 0) :=
  (u.frozen h).strong p n hs

private theorem average_le {ν : Measure (Config n)} [IsProbabilityMeasure ν] {g : Config n → ℝ}
    (h : MemLp g 2 ν) : ‖∫ x, g x ∂ν‖ ≤ √(∫ x, g x^2 ∂ν) := by
  have q := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (μ := ν)
    (f := g) (g := fun _ => (1:ℝ))
    (by simpa only [ENNReal.ofReal_ofNat] using h) (memLp_const _)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [Real.rpow_two, Real.sqrt_eq_rpow,sq_abs] using q

theorem Integrated.product_cont (u : Integrated γ T f a C) (h : Regular f a)
    (p : 0 < T) (g : Factors n) (l : 0 ≤ δ) {A : ℝ}
    (b : ∀ t ∈ Icc δ T, ∀ x, product g x ≤ A * ((f t).tensor n) x) :
    ContinuousOn (productPair C g) (Icc δ T) := by
  have sub : Icc δ T ⊆ Icc 0 T := Icc_subset_Icc_left l
  have j (t) (ht : t ∈ Icc 0 T) : MemLp (C n t) 2 (product g).prob := by
    obtain ⟨m,L,r⟩ := u.slices n t ht
    exact MemLp.of_bound m.aestronglyMeasurable L (ae_of_all _ r)
  intro t ht
  have k := (((u.strong h p n (sub ht)).mono_left (nhdsWithin_mono t sub)).const_mul A).sqrt
  rw [mul_zero,Real.sqrt_zero] at k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have jt := j t (sub ht)
  have jr := j r (sub hr)
  rw [productPair,productPair,← integral_sub (jr.integrable (by norm_num)) (jt.integrable (by norm_num))]
  refine (average_le (jr.sub jt)).trans (Real.sqrt_le_sqrt ?_)
  have v := u.frozen h
  have y := ((v.spatial n r (sub hr) r (sub hr)).sub
    (v.spatial n t (sub ht) r (sub hr))).integrable_sq
  rw [← PDF.prob_tensor,PDF.expect_int] at y
  have z := (jr.sub jt).integrable_sq
  rw [PDF.expect_int] at z
  rw [gap,← PDF.prob_tensor,PDF.expect,PDF.expect,← integral_const_mul]
  refine integral_mono z (y.const_mul _) fun x => ?_
  simp only [Pi.sub_apply,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b r hr x) (sq_nonneg _)

/-- Endpoint identification only needs a local time interval on which
the representative is continuous. -/
theorem Ramps.ending {y z : ℝ → ℝ} (e : Ramps T y z b) (l : 0 ≤ δ) (d : δ < T)
    (c : ContinuousOn y (Icc δ T)) (h : IntervalIntegrable z volume 0 T) :
    y T = b := by
  have p := l.trans_lt d
  have k := (version_ac b h).continuousOn
  rw [uIcc_of_le p.le] at k
  have v := k.mono (Icc_subset_Icc_left l)
  have i : IntervalIntegrable y volume δ T := c.intervalIntegrable_of_Icc d.le
  have j : IntervalIntegrable (version T b z) volume δ T := v.intervalIntegrable_of_Icc d.le
  have q : y =ᵐ[volume.restrict (Icc δ T)] version T b z := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc,EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [i.ae_hasDerivAt_integral,j.ae_hasDerivAt_integral] with t ht dt u
    have it : t ∈ uIcc δ T := by rw [uIcc_of_le d.le]; exact Ioo_subset_Icc_self u
    apply (ht it T (by simp)).unique
    refine (dt it T (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (l.trans_lt u.1) u.2] with s hs
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm s T (f := version T b z),
      e s hs,version_ramps b h s hs]
  exact (Measure.eqOn_of_ae_eq q c v (by rw [interior_Icc,closure_Ioo d.ne])
    (right_mem_Icc.mpr d.le)).trans version_end

end KacLandau.Hierarchy.Trace
end

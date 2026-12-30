import KacLandau.PrintedTransferPositive
import KacLandau.JointFullEnhanced
import KacLandau.EntropyBalanceWeak

/-! # Finite physical Fisher values on both sides of an increase

Entropy dissipation controls Fisher information for almost every time.
A strict increase is detected by a single compact test, so it persists
on a left neighborhood. No global logarithmic gradient bound is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed
open Barrier Parabolic.Interior JointFisher

variable {b t : ℝ} {F : Path} {U : ℝ → PDF Plane}

private theorem normalized_trajectory (h : b ∈ Ioc (0:ℝ) 1)
    (f : Flow (-3) (b^6) (step b) F) :
    ∃ U : ℝ → PDF Plane, Enhanced (-3) (b^6) (step b) (fun s => (U s).val) ∧
      ∀ s ≥ 0, (U s).val = (f.pdf s).val := by
  obtain ⟨M,w⟩ := (f.classical 0).bounded
  have r := pow_pos h.1 6
  let P := f.pdf 0
  have c : 0 < (∫ y, F 0 y)⁻¹ := inv_pos.mpr f.pos
  have a (x : Plane) : P x ≤ (∫ y, F 0 y)⁻¹ * max 1 M := by
    simp only [P,Flow.pdf,max_self]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((w 0 (left_mem_Icc.mpr le_rfl) x).trans (le_max_right _ _))) c.le
  obtain ⟨G,g,i,_⟩ := classical_bounded (γ := -3) le_rfl (by norm_num) r
    (step_profile h) (smooth_rate _ r (step_smooth b) (step_zero b)) (f.pdf_smooth le_rfl)
    (mul_pos c (zero_lt_one.trans_le (le_max_left _ _))) a
  refine ⟨G,g,fun s hs => ?_⟩
  have z : (G 0).val = fun x => (∫ y, F 0 y)⁻¹ * F 0 x := by
    rw [i]
    simp only [Flow.pdf,max_self]
  have j := (g.classical s).unique (mul_solution (f.classical s) ((∫ y, F 0 y)⁻¹))
    r.le (fun _ => (step_unit h _).1) z (right_mem_Icc.mpr hs)
  simpa only [Flow.pdf,max_eq_left hs] using j

private theorem normalized_finite (h : b ∈ Ioc (0:ℝ) 1)
    (a : Enhanced (-3) (b^6) (step b) (fun s => (U s).val))
    (m : Integrable energy (U 0).prob)
    (p : ∀ s ≥ 0, ∀ x, 0 < U s x) (ht : 0 < t) :
    Entropy.PairContinuous t U ∧ ∀ᵐ s ∂volume.restrict (Ioc 0 t), (U s).jointFisher ≠ ⊤ := by
  have cut : Entropy.Cut (step b) :=
    ⟨step_truncation h,(step_smooth b).continuous,fun r hr _ => step_zero b r hr⟩
  have w : Entropy.Flow (-3) (b^6) (step b) t U :=
    ⟨cut,pow_pos h.1 6,a.classical t,a.rhs.mono
      (Set.prod_mono Icc_subset_Ici_self (Subset.refl _)),fun s hs => p s hs.1,m⟩
  refine ⟨w.pair_continuous,?_⟩
  have i := w.thermal_finite (right_mem_Icc.mpr ht.le)
  simp only [Entropy.cylinder,Angular.Full.Trajectory.thermal_eq] at i
  filter_upwards [i.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with s hs u
  rw [PDF.jointFisher_eq_lintegral (w.pde.smooth s u),
    ← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ (density_nn _))]
  exact ENNReal.ofReal_ne_top

private theorem normalized_strict (ht : 0 < t) (c : Entropy.PairContinuous t U)
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (U s).jointFisher ≠ ⊤)
    (h : (U 0).jointFisher < (U t).jointFisher) :
    ∃ s ∈ Ioo 0 t, (U 0).jointFisher < (U s).jointFisher ∧ (U s).jointFisher ≠ ⊤ := by
  obtain ⟨v,hv⟩ := lt_iSup_iff.mp h
  have z : Icc 0 t ∈ 𝓝[<] t :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0,ht,Ioo_subset_Icc_self⟩
  have r := ((c _ (integrand_int v)) _ (right_mem_Icc.mpr ht.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem z)
  have q := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp r).eventually (lt_mem_nhds hv)
  obtain ⟨u,hu,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp q
  have pos : volume (Ioo (max 0 u) t) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (max_lt ht hu))
  have : NeZero (volume.restrict (Ioo (max 0 u) t)) :=
    ⟨fun e => pos (Measure.restrict_eq_zero.mp e)⟩
  have l : Ioo (max 0 u) t ⊆ Ioc 0 t :=
    fun _ hy => ⟨(max_lt_iff.mp hy.1).1,hy.2.le⟩
  obtain ⟨s,hs,fin⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset l a)).exists
  have gt : (U 0).jointFisher < ENNReal.ofReal (∫ x, integrand v x ∂(U s).prob) :=
    sub (show s ∈ Ioo u t from ⟨(max_lt_iff.mp hs.1).2,hs.2⟩)
  exact ⟨s,⟨(l hs).1,hs.2⟩,gt.trans_le (le_iSup
    (fun w : Field 2 => ENNReal.ofReal (∫ x, integrand w x ∂(U s).prob)) v),fin⟩

/-- Pick an earlier time where both Fisher integrals are finite. -/
theorem finite_earlier (h : b ∈ Ioc (0:ℝ) 1) (f : Flow (-3) (b^6) (step b) F)
    (m : Integrable (fun x => F 0 x * energy x)) (p : ∀ t ≥ 0, ∀ x, 0 < F t x)
    (ht : 0 < t) (inc : rawFisher (F 0) < rawFisher (F t)) :
    ∃ s ∈ Ioo 0 t, rawFisher (F 0) < rawFisher (F s) ∧ rawFisher (F s) < ⊤ := by
  obtain ⟨U,a,z⟩ := normalized_trajectory h f
  have j : Integrable energy (U 0).prob := by
    rw [PDF.expect_int,z 0 le_rfl]
    simp only [Flow.pdf,max_self,mul_assoc]
    exact m.const_mul _
  have l (s : ℝ) (hs : 0 ≤ s) (x : Plane) : 0 < U s x := by
    rw [z s hs]
    simp only [Flow.pdf,max_eq_left hs]
    exact mul_pos (inv_pos.mpr f.pos) (p s hs x)
  have e (s : ℝ) (hs : 0 ≤ s) :
      rawFisher (F s) = ENNReal.ofReal (∫ x, F 0 x) * (U s).jointFisher := by
    rw [f.raw_eq_joint hs]
    congr 1
    exact PDF.same_jointFisher (by unfold PDF.prob; rw [z s hs])
  rw [e 0 le_rfl,e t ht.le] at inc
  obtain ⟨c,i⟩ := normalized_finite h a j l ht
  have k : (U 0).jointFisher < (U t).jointFisher :=
    lt_of_not_ge fun r => inc.not_ge (mul_le_mul_right r _)
  obtain ⟨s,hs,w,y⟩ := normalized_strict ht c i k
  refine ⟨s,hs,?_⟩
  rw [e 0 le_rfl,e s hs.1.le]
  exact ⟨(ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr f.pos)
    ENNReal.ofReal_ne_top).mpr w, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr y)⟩

end KacLandau.Appendix.Printed
end

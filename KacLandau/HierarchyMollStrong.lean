import KacLandau.HierarchyMollWeak
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Strong convergence of the radial mollifiers in squared norm

The contraction uses only local integrability. In particular it applies
to the weak gradient without a global spatial L¹ assumption.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal Convolution RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Compactness

variable {n : ℕ} {T : ℝ} {f g : Config n → ℝ} {u : ℝ → Config n → ℝ}

theorem smooth_contraction (m : ℕ) (p : MemLp f 2 volume) :
    MemLp (mollify m f) 2 volume ∧ square (mollify m f) ≤ square f := by
  have c : Continuous (mollify m f) :=
    (kernel_compact m).continuous_convolution_right _ (p.locallyIntegrable (by norm_num))
      (kernel_smooth m).continuous
  have b (x) : (mollify m f x)^2 ≤ mollify m (fun y => f y ^ 2) x := by
    simpa only [mollify,kernel_one,mul_one] using
      convolution_sq_le p (kernel_smooth m).continuous (kernel_compact m) (kernel_nn m) x
  have j := int m p.integrable_sq
  have i := j.mono_nonneg (c.pow 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ b)
  exact ⟨(memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr i,
    (integral_mono i j b).trans_eq (Barrier.Entropy.Root.mass m p.integrable_sq)⟩

theorem smooth_sub (m : ℕ) (p : MemLp f 2 volume) (q : MemLp g 2 volume) :
    mollify m (f-g) = mollify m f - mollify m g := by
  have j {a : Config n → ℝ} (r : MemLp a 2 volume) (x : Config n) :
      Integrable (fun y => a y * kernel m (x-y)) :=
    (kernel_compact m).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (r.locallyIntegrable (by norm_num)) (kernel_smooth m).continuous x
  funext x
  simp only [mollify,convolution_mul,Pi.sub_apply,sub_mul,integral_sub (j p x) (j q x)]

theorem norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (p : MemLp f 2 μ) :
    ‖p.toLp f‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (p.coeFn_toLp.mono fun _ hx => by simp only [Real.inner_apply,hx,sq])

theorem square_sub (p : MemLp f 2 volume) (q : MemLp g 2 volume) :
    square (f-g) ≤ 2 * square f + 2 * square g := by
  have a : (∫ x, (f-g) x ^ 2) ≤ ∫ x, 2 * f x ^ 2 + 2 * g x ^ 2 := by
    refine integral_mono (p.sub q).integrable_sq
      ((p.integrable_sq.const_mul 2).add (q.integrable_sq.const_mul 2)) ?_
    intro x
    simp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (f x + g x)]
  rw [integral_add (p.integrable_sq.const_mul 2) (q.integrable_sq.const_mul 2),
    integral_const_mul,integral_const_mul] at a
  exact a

theorem smooth_continuous (d : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun m => square (mollify m f - f)) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous d
  have i : Integrable f := d.integrable_of_hasCompactSupport k
  have p : MemLp f 2 volume := d.memLp_of_hasCompactSupport k
  have h (x) : |f x| ≤ B := (Real.norm_eq_abs _).symm.le.trans (b x)
  have s := (strong i).mul_const (B+B)
  rw [zero_mul] at s
  refine squeeze_zero (fun _ => square_nn _) (fun m => ?_) s
  rw [lOne,← integral_mul_const]
  refine integral_mono (f := fun x => (mollify m f - f) x ^ 2)
    (((smooth_contraction m p).1.sub p).integrable_sq) (((int m i).sub i).abs.mul_const _) ?_
  intro x
  simp only [Pi.sub_apply]
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (Uniqueness.moll_bound m i (ae_of_all _ h) x) (h x))) (abs_nonneg _)

theorem strong_sq (p : MemLp f 2 volume) :
    Tendsto (fun m => square (mollify m f - f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := √(ε/16)
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨g,k,d,a⟩ := p.exist_eLpNorm_sub_le (by norm_num) (by norm_num) rp
  have q : MemLp g 2 volume := d.continuous.memLp_of_hasCompactSupport k
  have b : square (f-g) ≤ ε/16 := by
    have t : ‖(p.sub q).toLp (f-g)‖ ≤ r := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top a).trans_eq (ENNReal.toReal_ofReal rp.le)
    have j := pow_le_pow_left₀ (norm_nonneg _) t 2
    rw [norm_sq,show r^2 = ε/16 from Real.sq_sqrt (by positivity)] at j
    exact j
  filter_upwards [(smooth_continuous d.continuous k).eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with m hm
  rw [dist_zero_right,Real.norm_of_nonneg (square_nn _)]
  obtain ⟨y,z⟩ := smooth_contraction m (p.sub q)
  have t := square_sub ((smooth_contraction m q).1.sub q) ((p.sub q).sub y)
  rw [show mollify m g - g - (f - g - mollify m (f-g)) = mollify m f - f by
    rw [smooth_sub m p q]; abel] at t
  linarith only [b,hm,t,z,square_sub (p.sub q) y,he]

end KacLandau.Hierarchy.Bridge.Moll
end

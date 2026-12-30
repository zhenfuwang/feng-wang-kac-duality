import KacLandau.ParabolicDouble
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform convergence in L²

The double-time bound gives an upper estimate for the norms. Near a fixed
time s, testing against the limit density at s controls both distances to
that density. Compactness of the time interval makes this uniform.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {S : Scheme E} {P : PDF E} {M : ℝ}
  (a : Scheme.Start P M) (h : S.Reversible)

variable {Q R : PDF E}

def delta (P Q : PDF E) := ∫ y, (P y - Q y)^2

theorem delta_nn (P Q : PDF E) : 0 ≤ delta P Q := integral_nonneg fun _ => sq_nonneg _

theorem delta_eq (p : MemLp P.val 2) (q : MemLp Q.val 2) :
    delta P Q = overlap P P + overlap Q Q - 2 * overlap P Q := by
  have e (y) : (P y - Q y)^2 = P y * P y + Q y * Q y - 2 * (P y * Q y) := by ring
  simp only [delta,e,overlap]
  erw [integral_sub ((p.integrable_mul p).add (q.integrable_mul q))
      ((p.integrable_mul q).const_mul 2),
    integral_add (p.integrable_mul p) (q.integrable_mul q),integral_const_mul]
  rfl

theorem delta_triangle (p : MemLp P.val 2) (q : MemLp Q.val 2) (r : MemLp R.val 2) :
    delta P Q ≤ 2 * delta P R + 2 * delta Q R := by
  have e := ((p.sub r).integrable_sq).const_mul 2
  have f := ((q.sub r).integrable_sq).const_mul 2
  erw [delta,delta,delta,← integral_const_mul,← integral_const_mul,← integral_add e f]
  refine integral_mono (p.sub q).integrable_sq (e.add f) fun y => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (P y + Q y - 2*R y)]

variable {F : ℝ → ℝ → PDF E} {G : ℝ → PDF E} {T : ℝ}

theorem uniform_delta
    (p : ∀ t ≥ 0, MemLp (G t).val 2)
    (q : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, MemLp (F ε t).val 2)
    (e : ∀ t ≥ 0, overlap (G t) (G t) = overlap (G (2*t)) P)
    (u : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, overlap (F ε t) (F ε t) ≤ overlap (F ε (2*t)) P)
    (c : ∀ R : PDF E, ContinuousOn (fun t => overlap (G t) R) (Ici 0))
    (w : ∀ R : PDF E, TendstoUniformlyOn (fun ε t => overlap (F ε t) R)
      (fun t => overlap (G t) R) (𝓝[>] 0) (Icc 0 (2*T))) :
    TendstoUniformlyOn (fun ε t => delta (F ε t) (G t)) (fun _ => 0)
      (𝓝[>] 0) (Icc 0 T) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ d s hs
  have b : 0 < δ/16 := by positivity
  have y : ContinuousOn (fun t => delta (G t) (G s)) (Icc 0 T) := by
    have m : MapsTo (fun t : ℝ => 2*t) (Icc 0 T) (Ici 0) :=
      fun _ ht => mul_nonneg (by norm_num) ht.1
    have v := (c P).comp (continuous_const.mul continuous_id).continuousOn m
    refine ((v.add (continuousOn_const (c := overlap (G s) (G s)))).sub
      (((c (G s)).mono Icc_subset_Ici_self).const_mul 2)).congr fun t ht => ?_
    rw [delta_eq (p _ ht.1) (p _ hs.1),e _ ht.1]
    rfl
  have a : {t | delta (G t) (G s) < δ/16} ∈ 𝓝[Icc 0 T] s :=
    (y s hs).eventually (gt_mem_nhds (by simpa [delta] using b))
  refine ⟨_ , inter_mem a self_mem_nhdsWithin, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w P) _ b,
    Metric.tendstoUniformlyOn_iff.mp (w (G s)) _ b,
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε h k r
  intro t ht
  have small : delta (G t) (G s) < δ/16 := ht.1
  have i := ht.2.1
  have j := ht.2.2
  have x := h (2*t) ⟨by linarith, by linarith⟩
  have z := k t ⟨i,by linarith⟩
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (delta_nn _ _)]
  refine (delta_triangle (q _ r _ i) (p _ i) (p _ hs.1)).trans_lt ?_
  rw [delta_eq (q _ r _ i) (p _ hs.1),delta_eq (p _ i) (p _ hs.1),e _ i]
  rw [delta_eq (p _ i) (p _ hs.1),e _ i] at small
  rw [Real.dist_eq,abs_lt] at x z
  linarith [u ε r _ i]

end KacLandau.Parabolic
end

import KacLandau.HierarchyRegular

/-!
# Time tests on a final segment of the interval

Every fixed spatial density can have its own final time segment. The
terminal trace needs the tested equation on that segment only. The
finite hierarchy and the weak limit remain in the original time variable.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling

variable {R n k : ℕ} {s T γ B A M δ : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem ramp_of_terms (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (hn : 0 < n)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (g : Factors n) (m : ∀ i, Profile (g i).val)
    (hs : s ∈ Ioo 0 T) (dom : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ M * (f t).tensor n x)
    (P : PDF Velocity) (j : Profile P.val)
    (U : ℕ → ℝ → Term → ℝ) (Z : ℝ → ℝ)
    (ij : ∀ N i, IntervalIntegrable (fun t => U N t i) volume s T)
    (repr : ∀ᶠ N in atTop, ∀ t ∈ Ioo s T,
      Contractions γ (extend g P N) (W N) f a (prefixSet n N) t (unnormalize k B (U N) t))
    (L : Term → ℝ)
    (l : ∀ i, Tendsto (fun j => rescale n (σ j) (Trace.ramp s T (U (σ j))) i) atTop (𝓝 (L i)))
    (e : limiting n L = ∫ t in s..T, (t-s) * Z t) :
    (∫ t in s..T, Trace.productPair v g t) = (T-s)*0 - ∫ t in s..T, (t-s)*Z t := by
  let Y (N t) := 2 * B^k * testedCumulant (extend g P N) (W N) f (prefixSet n N) t
  have endp : Tendsto (fun j => Scaling.weight (σ j) n * Y (σ j) T) atTop (𝓝 0) :=
    Trace.signed_end_limit growth.tendsto_atTop hn c bp bd k (fun j => extend g P (σ j))
      (fun j => W (σ j)) (fun j => (dual (σ j)).2) (fun j => prefixSet n (σ j))
      (growth.tendsto_atTop.eventually ((eventually_ge_atTop n).mono
        fun _ hj => prefix_card hj)) f
  have cx := prefix_limit (W := W) (B := B) (k := k) h w growth hn P hs dom
  rw [← e]
  refine tendsto_nhds_unique cx (((endp.const_mul (T-s)).sub
    (tested_limit growth.tendsto_atTop n (u := fun j => Trace.ramp s T (U (σ j))) l)).congr' ?_)
  filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop n),
    growth.tendsto_atTop.eventually repr] with z hz rz
  let N := σ z
  have prof (i) : Profile (extend g P N i).val := by
    unfold extend
    split
    · exact m _
    exact j
  have cont : ContinuousOn (Y N) (Icc s T) :=
    continuousOn_const.mul (Trace.finite_cont h lo hi (dual N).2 _ _ hs.1)
  have eq (t) (ht : t ∈ Ioo s T) : HasDerivAt (Y N) (tested n N (U N t)) t := by
    have dt := rz t ht
    change Contractions γ (extend g P N) (W N) f a (prefixSet n N) t
      (unnormalize k B (U N) t) at dt
    unfold Contractions at dt
    have r := dt.tested_eq
    rw [prefix_card hz] at r
    have ne : 2 * B^k ≠ 0 := by positivity
    have u : tested n N (U N t) =
        2 * B^k * tested n N (unnormalize k B (U N) t) := by
      rw [tested,tested,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm (2 * B^k)]
      change _ = _ * (2 * B^k * ((2 * B^k)⁻¹ * U N t i))
      rw [mul_inv_cancel_left₀ ne]
    rw [u,r]
    exact ((finite_hierarchy (hn.trans_le hz) prof h lo hi (dual N).2
      ⟨hs.1.trans ht.1,ht.2⟩ (prefixSet n N)).2).const_mul _
  have it : IntervalIntegrable (fun t => tested n N (U N t)) volume s T :=
    IntervalIntegrable.sum terms fun i _ => (ij N i).const_mul _
  change (T-s) * (Scaling.weight N n * Y N T) -
    Scaling.weight N n * tested n N (Trace.ramp s T (U N)) =
      Scaling.weight N n * ∫ t in s..T, Y N t
  rw [Trace.ramp_finite hs.2 cont eq it,Trace.integrate_tested (ij N)]
  ring

theorem single_ramp (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (hn : 0 < S.card) (hp : p ∉ S) (hq : q ∉ S) (d : p ≠ q)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v) (cap : ∀ m N, Cap (times T) volume
      (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (g : Factors S.card) (m : ∀ i, Profile (g i).val)
    (hs : s ∈ Ioo 0 T) (dom : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ M * (f t).tensor S.card x)
    (P : PDF Velocity) (j : Profile P.val) (ad : Rows.Admissible f T G)
    (repr : RepresentsRows γ T f a G p q S W k B id g P) :
    (∫ t in s..T, Trace.productPair v g t) =
      (T-s)*0 - ∫ t in s..T, (t-s)*source f G p q S v t := by
  obtain ⟨L,l,e⟩ := ramp_convergence hp hq d hs w b cap ad
  exact ramp_of_terms h lo hi c bp bd dual hn growth w g m hs dom P j
    (fun N => row f G p q S (Rows.unscaled f (physical k B W) N)) (source f G p q S v)
    (fun N i => (integrated hs (bounded_unscaled (Φ := physical k B W)
      (fun m => cap m N)) ad p q S i).time) (repr s hs) L l e

open Trace in
theorem ending {y z : ℝ → ℝ} {b : ℝ}
    (e : ∀ s ∈ Ioo δ T, (∫ t in s..T, y t) = (T-s)*b - ∫ t in s..T, (t-s)*z t) (l : 0 ≤ δ) (d : δ < T)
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
    filter_upwards [Ioo_mem_nhds u.1 u.2] with s hs
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm s T (f := version T b z),
      e s hs,version_ramps b h s ⟨l.trans_lt hs.1,hs.2⟩]
  exact (Measure.eqOn_of_ae_eq q c v (by rw [interior_Icc,closure_Ioo d.ne])
    (right_mem_Icc.mpr d.le)).trans version_end

end KacLandau.Hierarchy.Bridge
end

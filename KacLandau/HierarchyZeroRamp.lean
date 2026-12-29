import KacLandau.HierarchyZeroData

/-! # Passing the order-zero equation to the endpoint -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem zero_ramp (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (g : Factors 0) (m : ∀ i, Profile (g i).val)
    (hs : s ∈ Ioo 0 T)
    (P : PDF Velocity) (j : Profile P.val)
    (U : ℕ → ℝ → Term → ℝ) (Z : ℝ → ℝ)
    (ij : ∀ N i, IntervalIntegrable (fun t => U N t i) volume s T)
    (repr : ∀ᶠ N in atTop, ∀ t ∈ Ioo s T,
      Contractions γ (extend g P N) (W N) f a (prefixSet 0 N) t (unnormalize k B (U N) t))
    (L : Term → ℝ)
    (l : ∀ i, Tendsto (fun j => rescale 0 (σ j) (Trace.ramp s T (U (σ j))) i) atTop (𝓝 (L i)))
    (e : limiting 0 L = ∫ t in s..T, (t-s) * Z t) :
    (∫ t in s..T, Trace.productPair v g t) =
      (T-s)*((∫ x, φ x ∂(f T).prob)^k) - ∫ t in s..T, (t-s)*Z t := by
  let Y := zeroth f k B W
  have endp : Tendsto (fun j => Scaling.weight (σ j) 0 * Y (σ j) T)
      atTop (𝓝 ((∫ x, φ x ∂(f T).prob)^k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi'
    simp [Y,zero_terminal hi' c bp bd dual,Scaling.weight]
  have cx : Tendsto (fun j => Scaling.weight (σ j) 0 * ∫ t in s..T, Y (σ j) t) atTop
      (𝓝 (∫ t in s..T, Trace.productPair v g t)) := by
    simpa [Scaling.weight,Y] using zero_limit h w g hs
  rw [← e]
  refine tendsto_nhds_unique cx (((endp.const_mul (T-s)).sub
    (tested_limit growth.tendsto_atTop 0 (u := fun j => Trace.ramp s T (U (σ j))) l)).congr' ?_)
  filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop 1),
    growth.tendsto_atTop.eventually repr] with z hz rz
  let N := σ z
  have prof (i) : Profile (extend g P N i).val := by
    unfold extend
    split
    · exact m _
    exact j
  have ydef : Y N = fun t => 2 * B^k * testedCumulant (extend g P N) (W N) f
      (prefixSet 0 N) t - B^k := funext (zero_eq (extend g P N))
  have cont : ContinuousOn (Y N) (Icc s T) := by
    rw [ydef]
    exact (continuousOn_const.mul (Trace.finite_cont h lo hi (dual N).2 _ _ hs.1)).sub
      continuousOn_const
  have eq (t) (ht : t ∈ Ioo s T) : HasDerivAt (Y N) (tested 0 N (U N t)) t := by
    have dt := rz t ht
    change Contractions γ (extend g P N) (W N) f a (prefixSet 0 N) t
      (unnormalize k B (U N) t) at dt
    unfold Contractions at dt
    have r := dt.tested_eq
    rw [prefix_card (Nat.zero_le N)] at r
    have ne : 2 * B^k ≠ 0 := by positivity
    have u : tested 0 N (U N t) =
        2 * B^k * tested 0 N (unnormalize k B (U N) t) := by
      rw [tested,tested,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm (2 * B^k)]
      change _ = _ * (2 * B^k * ((2 * B^k)⁻¹ * U N t i))
      rw [mul_inv_cancel_left₀ ne]
    rw [u,r,ydef]
    exact ((finite_hierarchy (show 0 < N from hz) prof h lo hi (dual N).2
      ⟨hs.1.trans ht.1,ht.2⟩ (prefixSet 0 N)).2).const_mul _ |>.sub_const _
  have it : IntervalIntegrable (fun t => tested 0 N (U N t)) volume s T :=
    IntervalIntegrable.sum terms fun i _ => (ij N i).const_mul _
  change (T-s) * (Scaling.weight N 0 * Y N T) -
    Scaling.weight N 0 * tested 0 N (Trace.ramp s T (U N)) =
      Scaling.weight N 0 * ∫ t in s..T, Y N t
  rw [Trace.ramp_finite hs.2 cont eq it,Trace.integrate_tested (ij N)]
  ring

end KacLandau.Hierarchy.Bridge
end

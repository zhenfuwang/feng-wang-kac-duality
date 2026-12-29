import KacLandau.HierarchyOriginal

/-! # Convergence of the tested correlations at an intermediate time

Integrating the finite derivative against a ramp recovers the upper
endpoint from two time integrals. Both have limits along the original
weakly convergent subsequence.
-/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}

theorem intermediate_ramp (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (le : τ ≤ T) (hn : 0 < n)
    (growth : StrictMono σ) (w : TestsLimit f τ (physical k B W) σ v)
    (g : Factors n) (m : ∀ i, Profile (g i).val)
    (hs : s ∈ Ioo 0 τ) (dom : ∀ t ∈ Ioc s τ, ∀ x, product g x ≤ M * (f t).tensor n x)
    (P : PDF Velocity) (j : Profile P.val)
    (U : ℕ → ℝ → Term → ℝ) (Z : ℝ → ℝ)
    (ij : ∀ N i, IntervalIntegrable (fun t => U N t i) volume s τ)
    (repr : ∀ᶠ N in atTop, ∀ t ∈ Ioo s τ,
      Contractions γ (extend g P N) (W N) f a (prefixSet n N) t (unnormalize k B (U N) t))
    (L : Term → ℝ)
    (l : ∀ i, Tendsto (fun j => rescale n (σ j) (Trace.ramp s τ (U (σ j))) i) atTop (𝓝 (L i)))
    (e : limiting n L = ∫ t in s..τ, (t-s) * Z t) :
    Tendsto (fun j => Scaling.weight (σ j) n * (2 * B^k *
      testedCumulant (extend g P (σ j)) (W (σ j)) f (prefixSet n (σ j)) τ)) atTop
      (𝓝 (((∫ t in s..τ, Trace.productPair v g t) + ∫ t in s..τ, (t-s)*Z t) / (τ-s))) := by
  let Y (N t) := 2 * B^k * testedCumulant (extend g P N) (W N) f (prefixSet n N) t
  have cx := prefix_limit (W := W) (B := B) (k := k) h w growth hn P hs dom
  rw [← e]
  refine ((cx.add (tested_limit growth.tendsto_atTop n
    (u := fun j => Trace.ramp s τ (U (σ j))) l)).div_const (τ-s)).congr' ?_
  filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop n),
    growth.tendsto_atTop.eventually repr] with z hz rz
  let N := σ z
  have prof (i) : Profile (extend g P N i).val := by
    unfold extend
    split
    · exact m _
    exact j
  have cont : ContinuousOn (Y N) (Icc s τ) :=
    continuousOn_const.mul ((Trace.finite_cont h lo hi (dual N).2 _ _ hs.1).mono
      (Icc_subset_Icc_right le))
  have eq (t) (ht : t ∈ Ioo s τ) : HasDerivAt (Y N) (tested n N (U N t)) t := by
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
      ⟨hs.1.trans ht.1,ht.2.trans_le le⟩ (prefixSet n N)).2).const_mul _
  have it : IntervalIntegrable (fun t => tested n N (U N t)) volume s τ :=
    IntervalIntegrable.sum terms fun i _ => (ij N i).const_mul _
  change (Scaling.weight N n * (∫ t in s..τ, Y N t) +
    Scaling.weight N n * tested n N (Trace.ramp s τ (U N))) / (τ-s) =
    Scaling.weight N n * Y N τ
  rw [div_eq_iff (sub_pos.mpr hs.2).ne',Trace.ramp_finite hs.2 cont eq it,Trace.integrate_tested (ij N)]
  ring


end KacLandau.Hierarchy.Bridge
end

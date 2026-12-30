import KacLandau.HierarchyDirectPlain

/-! # The finite integral identity including both endpoints of the time interval -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {W : ∀ N, ℝ → Test (Config N)}

theorem endpoint {F : Ensemble} (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W) (g : Factors 0)
    (U : ℕ → ℝ → Term → ℝ) (D : ℕ → Term → ℝ)
    (ij : ∀ i, Plain 0 T (fun t => U N t i) (D N i)) (hn : 0 < N) (nk : k ≤ N)
    (repr : ∀ t ∈ Ioo 0 T, Contractions γ (Bridge.extend g (f T) N) (W N) f a
      (prefixSet 0 N) t (unnormalize k B (U N) t)) :
    (∫ x, φ x ∂(f T).prob)^k - (∫ y, ∏ i, φ (y i) ∂((F N T).marginal (f T) k).prob) =
      tested 0 N (D N) := by
  let Y := zeroth f k B W
  have prof (i) : Profile (Bridge.extend g (f T) N i).val := by
    unfold Bridge.extend
    split
    · omega
    exact (h.reference mom).toRegular.profile tp
  have r := Duality.trace h sys info mom tp (observable k c bp bd N)
  have cont : ContinuousOn (Y N) (Icc 0 T) := by
    refine (show ContinuousOn (fun t => 2 * B^k * Duality.pairing γ T f (observable k c bp bd N) t - B^k) (Icc 0 T) from (continuousOn_const.mul r.cont).sub continuousOn_const).congr (fun t _ => ?_)
    have z := (dual N).2 t _ ((f t).tensor N).int
    rw [prod_eq] at z
    exact congrArg (fun u => 2 * B^k * u - B^k) z.symm
  have ydef : Y N = fun t => 2 * B^k * testedCumulant (Bridge.extend g (f T) N) (W N) f
      (prefixSet 0 N) t - B^k := funext (zero_eq (Bridge.extend g (f T) N))
  have eq (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (Y N) (tested 0 N (U N t)) t := by
    have dt := repr t ht
    change Contractions γ (Bridge.extend g (f T) N) (W N) f a (prefixSet 0 N) t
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
    exact ((finite_hierarchy (show 0 < N from hn) prof (h.reference mom).toRegular h.lower h.upper (dual N).2
      ht (prefixSet 0 N)).2).const_mul _ |>.sub_const _
  have it : IntervalIntegrable (fun t => tested 0 N (U N t)) volume 0 T :=
    IntervalIntegrable.sum terms fun i _ => (ij i).time.const_mul _

  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le tp.le cont eq it
  have u : Y N 0 = (∫ y, ∏ i, φ (y i) ∂((F N T).marginal (f T) k).prob) := by
    rw [← initial_pairing h sys tp nk c bp bd (dual N).2]
    simp only [signed,integral_sub (((W N 0).integrable _).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    rfl
  rw [← zero_terminal (f := f) nk c bp bd dual,← u,← q]
  simp only [tested]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (ij i).time.const_mul _)]
  exact sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul,(ij i).eval]

end KacLandau.Hierarchy.Exchange.Identify
end

import KacLandau.HierarchyPhysicalProbeRamp

/-! # Absolute continuity up to time zero and uniform bounds on the test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

theorem stopped_tensor (h : Regular f a) (hs : 0 < s) (d : s ≤ T) (x : Config n) :
    AbsolutelyContinuousOnInterval (fun r => (f (max s r)).tensor n x) 0 T := by
  obtain ⟨C,c,b⟩ := tensorDot_uniform h hs T n
  let U (r : ℝ) := (f r).tensor n x
  let D (r : ℝ) := tensorDot n (f r).val (a r) x
  have y : LipschitzOnWith ⟨C,c⟩ U (Icc s T) := by
    refine (convex_Icc s T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := D) (fun r hr => ?_) (fun r hr => ?_)
    · have j : HasDerivAt U (D r) r := hasDeriv_tensor (h.deriv r (hs.trans_le hr.1)) n x
      exact j.hasDerivWithinAt
    change ‖D r‖ ≤ C
    rw [Real.norm_eq_abs]
    exact b r hr x
  have m : MapsTo (fun r => max s r) (uIcc 0 T) (Icc s T) := by
    rw [uIcc_of_le (hs.le.trans d)]
    exact fun _ hr => ⟨le_max_left _ _,max_le d hr.2⟩
  exact (y.comp ((LipschitzWith.const s).max LipschitzWith.id).lipschitzOnWith m)
    |>.absolutelyContinuousOnInterval

theorem time_ac (h : Regular f a) (hs : 0 < s) (sb : s < b) (bt : b ≤ T)
    (k : ℕ) (x : Config n) :
    AbsolutelyContinuousOnInterval (fun r => densityTest f k s b (r,x)) 0 T := by
  have j : AbsolutelyContinuousOnInterval (ramp s b) 0 T :=
    (ramp_lip s b).lipschitzOnWith.absolutelyContinuousOnInterval
  have c : AbsolutelyContinuousOnInterval (fun _ => cutoff k x) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have e : (fun r => densityTest f k s b (r,x)) =
      (ramp s b * (fun _ => cutoff k x)) * (fun r => (f (max s r)).tensor n x) := by
    funext r
    rcases le_total s r with hr|hr
    · simp only [Pi.mul_apply,max_eq_right hr,densityTest]
    simp [densityTest,ramp_zero sb hr]
  rw [e]
  exact (j.mul c).mul (stopped_tensor h hs (sb.le.trans bt) x)

theorem tensor_bound (h : SmoothSolution γ M f a) (p : 0 < t) (x : Config n) :
    (f t).tensor n x ≤ M^n := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using!
    Finset.prod_le_prod (s := Finset.univ) (f := fun i => f t (x i))
      (g := fun _ => M) (fun _ _ => (f t).nonneg _) (fun _ _ => h.cap h.bounded _ p _)

theorem cutoff_norm (k : ℕ) (x : Config n) : ‖cutoff k x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ cutoff k x from shellCut_nn _ _)]
  exact shellCut_le _ _

theorem global_bound (h : SmoothSolution γ M f a) (hs : 0 < s) (sb : s < b)
    (k : ℕ) (z : ℝ × Config n) :
    ‖densityTest f k s b z‖ ≤ (b-s) * M^n := by
  have m : 0 < M := lt_of_lt_of_le zero_lt_one h.one
  have y := sub_pos.mpr sb
  by_cases d : s < z.1
  · have p := hs.trans d
    rw [densityTest,norm_mul,norm_mul,Real.norm_of_nonneg (ramp_bounds sb _).1,
      Real.norm_of_nonneg (((f _).tensor n).nonneg _)]
    exact mul_le_mul ((mul_le_of_le_one_right (ramp_bounds sb _).1 (cutoff_norm k _)).trans
      (ramp_bounds sb _).2) (tensor_bound h p _) (((f _).tensor n).nonneg _) y.le
  simp only [densityTest,ramp_zero sb (le_of_not_gt d),zero_mul,norm_zero]
  positivity

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

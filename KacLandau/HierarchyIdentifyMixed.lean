import KacLandau.HierarchyIdentifyEquation

/-! # The two-particle operator for unequal test factors -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem mixed_flip (γ : ℝ) (F G : Velocity → ℝ) (x y : Velocity) :
    mixedRaw γ F G x y = mixedRaw γ G F y x := by
  unfold mixedRaw pairOp contract dot
  rw [← neg_sub x y]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [diffusion_neg]; unfold mixedPairHess; ring
  · exact congrArg (2 * ·) (sum_congr rfl fun i _ => by rw [drift_neg]; unfold mixedPairGrad; ring)

theorem mixed_shift {F G : Velocity → ℝ} (d : ContDiff ℝ 2 F) (s : ContDiff ℝ 2 G)
    (x y : Velocity) (i j : Axis) :
    dir (basis i) (fun z => F (x+z) * G (y-z)) 0 = mixedPairGrad F G x y i ∧
    dd (basis i) (basis j) (fun z => F (x+z) * G (y-z)) 0 = mixedPairHess F G x y i j := by
  have h : ContDiff ℝ 2 (fun z => F (x+z)) := by fun_prop
  have k : ContDiff ℝ 2 (fun z => G (y-z)) := by fun_prop
  rw [dir_mul _ _ (h.differentiable (by decide)) (k.differentiable (by decide)),
    dd_mul _ _ _ h k,dd_plus _ d,dd_minus _ s,
    dir_plus _ d,dir_minus _ s,dir_plus _ d,dir_minus _ s,add_zero,sub_zero]
  unfold mixedPairGrad mixedPairHess grad hess
  constructor <;> ring

theorem shifted_edge {F G : Velocity → ℝ} {W : Config R → ℝ}
    {C : ℝ} (d : ContDiff ℝ 2 F) (s : ContDiff ℝ 2 G) (h : ContDiff ℝ 2 W)
    (x : Config R) (i j : Fin R)
    (shift : (fun z => W (x + kick i j z)) = fun z => C * (F (x i+z) * G (x j-z))) :
    edgeAction γ W i j x = C * mixedRaw γ F G (x i) (x j) := by
  have r : ContDiff ℝ 2 (fun z => F (x i+z) * G (x j-z)) := by fun_prop
  have first : relGrad i j W x = fun l => C * mixedPairGrad F G (x i) (x j) l := by
    funext l
    have q := dir_comp (basis l) 0 (kick i j)
      (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x) (h.differentiable (by decide))
    rw [shift,map_zero,add_zero] at q
    change dir (kick i j (basis l)) W x = _
    rw [← q,dir_mul _ _ (differentiable_const C) (r.differentiable (by decide)),
      (mixed_shift d s _ _ l l).1]
    simp [dir]
  have second : relHess i j W x = fun l m => C * mixedPairHess F G (x i) (x j) l m := by
    funext l m
    have q := dd_comp (basis l) (basis m) 0 (kick i j)
      (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x) (by fun_prop) h
    rw [shift,map_zero,add_zero] at q
    change dd (kick i j (basis l)) (kick i j (basis m)) W x = _
    have k : ContDiff ℝ 2 (fun _ : Velocity => C) := contDiff_const
    rw [← q,dd_mul _ _ _ k r,(mixed_shift d s _ _ l m).2,← dir_dir _ _ _ k]
    have u (v : Velocity) : dir v (fun _ => C) = fun _ => 0 := funext fun _ => by simp [dir]
    rw [u,u]
    simp [dir]
  rw [edgeAction,first,second,scale_pairOp]
  rfl

end KacLandau.Hierarchy.Exchange.Identify
end

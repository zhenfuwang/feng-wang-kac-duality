import KacLandau.HierarchyPhysicalProbeMeas

/-! # Uniform spatial bounds on the positive-time strip -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

theorem ramp_jet (sb : s < b) (t : ℝ) (x : Config n) :
    JetBound (fun _ => ramp s b t) x (b-s) := by
  have d := sub_pos.mpr sb
  refine ⟨contDiff_const,?_,fun u => ?_,fun u v => ?_⟩
  · rw [abs_of_nonneg (ramp_bounds sb _).1]
    exact (ramp_bounds sb _).2
  · simp [dir]; positivity
  simp [dd]; positivity

def frozen (f : Curve) (s b t : ℝ) (x : Config n) := ramp s b t * (f t).tensor n x

theorem test_jet (h : Regular f a) (hs : 0 < s) (sb : s < b) (T : ℝ) (n : ℕ) :
    ∃ C, ∀ t ∈ Icc s T, ∀ x : Config n,
      JetBound (frozen f s b t) x C := by
  obtain ⟨B,r⟩ := prefix_tensor_jet h hs T (n := n) le_rfl
  refine ⟨4 * (b-s) * B,fun t ht x => ?_⟩
  have d : JetBound (fun y => (f t).tensor n y) x B := r t ht x
  exact (ramp_jet sb t x).mul d

theorem test_eq (f : Curve) (s b t : ℝ) (k n : ℕ) :
    (fun x : Config n => densityTest f k s b (t,x)) = fun y =>
      frozen f s b t y * cutoff k y := by
  funext x
  simp only [densityTest,frozen]
  ring

theorem test_early (sb : s < b) (ht : t ≤ s) (f : Curve) (k n : ℕ) :
    (fun x : Config n => densityTest f k s b (t,x)) = fun _ => 0 := by
  funext x
  simp only [densityTest,ramp_zero sb ht,zero_mul]

theorem test_smooth (h : Regular f a) (hs : 0 < s) (sb : s < b) (k n : ℕ) (t : ℝ) :
    ContDiff ℝ 2 (fun x : Config n => densityTest f k s b (t,x)) := by
  rcases le_or_gt t s with ht|ht
  · rw [test_early sb ht f k n]
    exact contDiff_const
  unfold densityTest
  exact ((contDiff_const (c := ramp s b t)).mul (cutoff_smooth k)).mul ((h.profile (hs.trans ht)).tensor_smooth n)

theorem test_support (f : Curve) (k : ℕ) (s b t : ℝ) :
    tsupport (fun x : Config n => densityTest f k s b (t,x)) ⊆ tsupport (cutoff k) := by
  apply closure_mono
  intro y hy
  contrapose! hy
  apply Function.notMem_support.mpr
  simp [densityTest,Function.notMem_support.mp hy]

theorem time_bound (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (sb : s < b) (T : ℝ) (k n : ℕ) :
    ∃ C, ∀ t ∈ Icc s T, ∀ x : Config n, ‖densityTime f a k s b (t,x)‖ ≤ C := by
  obtain ⟨D,_,u⟩ := tensorDot_uniform (h.reference mom).toRegular hs T n
  refine ⟨M^n + (b-s)*D,fun t ht x => ?_⟩
  have p := hs.trans_le ht.1
  have w := window_bounds s b t
  have r := ramp_bounds sb t
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg w.1,Real.norm_of_nonneg (((f _).tensor n).nonneg _)]
    exact (mul_le_of_le_one_left (((f _).tensor n).nonneg _)
      ((mul_le_of_le_one_right w.1 (cutoff_norm k _)).trans w.2)).trans (tensor_bound h p x)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg r.1,Real.norm_eq_abs]
  exact mul_le_mul ((mul_le_of_le_one_right r.1 (cutoff_norm k _)).trans r.2)
    (u t ht x) (abs_nonneg _) (sub_nonneg.mpr sb.le)

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

import KacLandau.HierarchyPhysicalProbeJets

/-! # Directional first and second derivative bounds for the localized test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Compactness Barrier Bridge.Moll
variable {γ M T s b t : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}

namespace PhysicalProbe

private theorem mul_bound {u v A B : ℝ} (a : |u| ≤ A) (b : |v| ≤ B) : |u * v| ≤ A * B :=
  (abs_mul _ _).le.trans (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a))

theorem first_bound (h : Regular f a) (hs : 0 < s) (sb : s < b) (T : ℝ)
    (k : ℕ) (u : Config n) :
    ∃ C, ∀ t ∈ Icc s T, ∀ x : Config n,
      ‖dir u (fun y => densityTest f k s b (t,y)) x‖ ≤ C := by
  obtain ⟨D,_,d⟩ := rescaled u u
  obtain ⟨C,c⟩ := test_jet h hs sb T n
  refine ⟨C * (radius k * D) + 1 * (C * ‖u‖),fun t ht x => ?_⟩
  have z := c t ht x
  have a : |cutoff k x| ≤ 1 := by simpa only [Real.norm_eq_abs] using cutoff_norm k x
  rw [Real.norm_eq_abs,test_eq,dir_mul _ _ (z.smooth.differentiable (by decide))
    ((cutoff_smooth k).differentiable (by decide))]
  exact (abs_add_le _ _).trans (add_le_add (mul_bound z.val (d k x).1)
    (mul_bound a (z.first u)))

theorem second_bound (h : Regular f a) (hs : 0 < s) (sb : s < b) (T : ℝ)
    (k : ℕ) (u v : Config n) :
    ∃ C, ∀ t ∈ Icc s T, ∀ x : Config n,
      ‖dir u (dir v (fun y => densityTest f k s b (t,y))) x‖ ≤ C := by
  obtain ⟨D,_,d⟩ := rescaled u v
  obtain ⟨E,_,e⟩ := rescaled v v
  obtain ⟨C,c⟩ := test_jet h hs sb T n
  refine ⟨(C * (radius k * D) + (radius k * E) * (C * ‖u‖)) +
    (1 * (C * ‖u‖ * ‖v‖) + (C * ‖v‖) * (radius k * D)),fun t ht x => ?_⟩
  have z := c t ht x
  have a : |cutoff k x| ≤ 1 := by simpa only [Real.norm_eq_abs] using cutoff_norm k x
  rw [Real.norm_eq_abs,dir_dir _ _ _ (test_smooth h hs sb k n t),test_eq,
    dd_mul _ _ _ z.smooth (cutoff_smooth k)]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (mul_bound z.val (d k x).2)
      (mul_bound (e k x).1 (z.first u))))
    ((abs_add_le _ _).trans (add_le_add (mul_bound a (z.second u v))
      (mul_bound (z.first v) (d k x).1))))

end PhysicalProbe

end KacLandau.Hierarchy.Exchange
end

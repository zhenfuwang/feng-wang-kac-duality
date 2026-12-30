import KacLandau.HierarchyDirectClipLimit

/-! # A one-sided dominated limit for the energy identity -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

theorem upper_limit {Y R : ℕ → ℝ → ℝ} {J W : ℝ → ℝ}
    (y : ∀ k, IntegrableOn (Y k) (Ioc 0 T) ∧ (∫ t in Ioc (0:ℝ) T, Y k t) = 0)
    (j : IntegrableOn J (Ioc 0 T)) (w : IntegrableOn W (Ioc 0 T))
    (l : ∀ k, Y k ≤ᵐ[volume.restrict (Ioc 0 T)] R k)
    (u : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ k, R k t ≤ W t)
    (q : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun k => R k t) atTop (𝓝 (J t))) :
    0 ≤ ∫ t in Ioc (0:ℝ) T, J t := by
  let Z := fun k t => max (Y k t - J t) 0
  have z (k) : IntegrableOn (Z k) (Ioc 0 T) :=
    ((y k).1.integrable.sub j.integrable).pos_part
  have b : IntegrableOn (fun t => max (W t - J t) 0) (Ioc 0 T) :=
    (w.integrable.sub j.integrable).pos_part
  have e := tendsto_integral_of_dominated_convergence (F := Z) (f := fun _ => (0:ℝ))
    _ (fun k => (z k).integrable.aestronglyMeasurable) b.integrable
    (fun k => by
      filter_upwards [l k,u] with t lt ut
      rw [Real.norm_of_nonneg (show 0 ≤ Z k t from le_max_right _ _)]
      exact max_le_max (sub_le_sub (lt.trans (ut k)) le_rfl) le_rfl)
    (by
      filter_upwards [ae_all_iff.mpr l,q] with t lt qt
      have h := (qt.sub_const (J t)).max (tendsto_const_nhds (x := (0:ℝ)))
      rw [sub_self,max_self] at h
      exact squeeze_zero (fun _ => le_max_right _ _)
        (fun k => max_le_max (sub_le_sub (lt k) le_rfl) le_rfl) h)
  rw [integral_zero] at e
  have a := e.const_add (∫ t in Ioc (0:ℝ) T, J t)
  rw [add_zero] at a
  apply ge_of_tendsto a
  refine Eventually.of_forall fun k => ?_
  refine (y k).2.ge.trans ?_
  rw [← integral_add j.integrable (z k).integrable]
  exact integral_mono (y k).1.integrable (j.integrable.add (z k).integrable)
    (fun t => by simpa only [Pi.add_apply,add_comm] using
      (sub_le_iff_le_add.mp (show Y k t - J t ≤ Z k t from le_max_left _ _)))

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

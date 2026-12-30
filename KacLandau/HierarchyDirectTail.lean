import KacLandau.HierarchyDirectRight

/-! # Recovering the signed differential bound from the localized balance -/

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
open PhysicalProbe
variable {X K : ℝ → ℝ}

theorem pointwise (tp : 0 < T) (i : IntegrableOn X (Ioc 0 T)) (j' : IntegrableOn K (Ioc 0 T))
    (h : ∀ s B, 0 < s → s < B → B ≤ T → 0 ≤ ∫ t in Ioc (0:ℝ) T, target X K s B t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), X t ≤ -(∫ r in Ioc t T, K r) := by
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le).mpr i
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [j.ae_hasDerivAt_integral] with t ht u
  have a : t ∈ uIcc 0 T := by rw [uIcc_of_le tp.le]; exact Ioo_subset_Icc_self u
  have e := Difference.diff_limit (ht a 0 (by simp))
  refine le_of_tendsto_of_tendsto e (ramp_limit j' u.1) ?_
  filter_upwards [(Difference.shift t).eventually (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds u.2))] with k hk
  have c := lt_add_of_pos_right t (radius_pos k)
  have d := (show t + radius k < T from hk).le
  have y (x) (l : x ∈ Icc 0 T) : IntervalIntegrable X volume 0 x :=
    j.mono_set (by rw [uIcc_of_le tp.le,uIcc_of_le l.1]; exact Icc_subset_Icc_right l.2)
  have g := average i j' u.1 c d (h t (t+radius k) u.1 c d)
  unfold Difference.diff
  rw [intervalIntegral.integral_interval_sub_left (y _ ⟨u.1.le.trans c.le,d⟩)
    (y _ (Ioo_subset_Icc_self u)),intervalIntegral.integral_of_le c.le]
  exact div_le_div_of_nonneg_right g (radius_pos _).le

theorem energy_int (cap : ∀ j, Cap (times T) volume (lift f (v j)) A) (n : ℕ) :
    IntegrableOn (fun t => levelEnergy f v n t / 2) (Ioc 0 T) := by
  have l : IntegrableOn (fun _ => A^2) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  have m : AEStronglyMeasurable (levelEnergy f v n) (volume.restrict (Ioc 0 T)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (mass_meas (cap n).meas).congr (ae_of_all _ (lift_mass f (v n)))
  exact (l.integrable.mono_nonneg m ((cap_bound cap n).mono fun _ y => y.1)
    ((cap_bound cap n).mono fun _ y => y.2)).div_const 2

theorem tail (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (sp : Rows.Spatial f T v)
    (m : ∀ j, Rows.Joint (v j)) (cap : ∀ j, Cap (times T) volume (lift f (v j)) A)
    (sym : Identify.Symmetric f T v)
    (q : LinearSystem γ T f a v) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ -levelEnergy f v (n+1) t / 2 -
      ∫ r in Ioc t T, interactions γ f a (n+1) (v (n+1)) v r := by
  have j : IntegrableOn (interactions γ f a (n+1) (v (n+1)) v) (Ioc 0 T) :=
    kernel_integrable h info mom tp (m _) (m _) (sp _) (sp _) (cap _) (cap _) _ _
  have i := energy_int cap (n+1)
  suffices ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v (n+1) t / 2 ≤
      -(∫ r in Ioc t T, interactions γ f a (n+1) (v (n+1)) v r) by
    filter_upwards [this] with t ht
    linarith only [ht]
  obtain ⟨U,W,w,u,r⟩ := rates h info mom tp
  apply pointwise tp i j
  intro s B hs sb bt
  obtain ⟨Z,z,g⟩ := majorant h info mom tp sp m cap r w u n sb
  let c := fun k => (q n k s B hs sb bt).some
  let p := fun k => (c k).patch h mom hs sb bt
  choose D d using fun k => (p k).eqn.derivatives
  refine upper_limit (fun k => balance (p k) sp m (d k)) (target_int i j sb) z ?_ g
    (adjusted_limit h info mom tp sp m cap sym r n s B)
  intro k
  filter_upwards [heat_bound (c k) h mom hs sb bt (d k) (m _) sp r] with t ht
  unfold adjusted
  rw [mul_add]
  linarith only [ht]

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

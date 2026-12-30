import KacLandau.JointFullTrajectory

/-! # Localized integration of a scalar differential inequality -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

variable {n : ℕ} {T s t r : ℝ} {φ : Config n → ℝ} {u v : ℝ × Config n → ℝ}

theorem compact_bound (h : ContinuousOn u (Icc r T ×ˢ univ))
    (c : Continuous φ) (k : HasCompactSupport φ) :
    ∃ b : Config n → ℝ, Integrable b ∧ ∀ t ∈ Icc r T, ∀ x, ‖φ x * u (t,x)‖ ≤ b x := by
  obtain ⟨K,y⟩ := (isCompact_Icc.prod k.isCompact).exists_bound_of_continuousOn
    (h.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))
  refine ⟨fun x => ‖φ x‖ * K,((c.norm).integrable_of_hasCompactSupport k.norm).mul_const K,
    fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (y (t,x) ⟨ht,hx⟩) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem Q_cont (h : ContinuousOn u (Icc 0 T ×ˢ univ))
    (c : Continuous φ) (k : HasCompactSupport φ) :
    ContinuousOn (fun s => ∫ x, φ x * u (s,x)) (Icc 0 T) := by
  obtain ⟨b,i,j⟩ := compact_bound h c k
  refine continuousOn_of_dominated (fun s hs => (c.mul (slice h hs)).aestronglyMeasurable)
    (fun s hs => ae_of_all _ (j s hs)) i (ae_of_all _ fun x => ?_)
  exact (h.comp' (f := fun t => (t,x)) (by fun_prop)
    (fun _ hs => ⟨hs,mem_univ _⟩)).const_mul _

theorem Q_deriv (h : ContinuousOn u (Icc 0 T ×ˢ univ)) (w : ContinuousOn v (Ioc 0 T ×ˢ univ))
    (d : ∀ s ∈ Ioc 0 T, ∀ x, HasDerivAt (fun t => u (t,x)) (v (s,x)) s)
    (c : Continuous φ) (k : HasCompactSupport φ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, φ x * u (s,x)) (∫ x, φ x * v (t,x)) t := by
  obtain ⟨l,p,q⟩ := exists_between ht.1
  have e : Icc l T ⊆ Ioc 0 T := fun _ hs => ⟨p.trans_le hs.1,hs.2⟩
  have r := w.mono (Set.prod_mono e (Subset.refl _))
  have y : Icc l T ∈ 𝓝 t := Icc_mem_nhds q ht.2
  obtain ⟨b,i,j⟩ := compact_bound r c k
  have z : Continuous (fun x => v (t,x)) :=
    w.comp_continuous (f := fun x => (t,x)) (by fun_prop)
      (fun _ => ⟨⟨ht.1,ht.2.le⟩,mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => φ x * u (s,x)) (F' := fun s x => φ x * v (s,x)) y ?_
    ((c.mul (slice h (Ioo_subset_Icc_self ht))).integrable_of_hasCompactSupport k.mul_right)
    (c.mul z).aestronglyMeasurable (ae_of_all _ fun x s hs => j s hs x)
    i (ae_of_all _ fun x s hs => (d s (e hs) x).const_mul _)).2
  filter_upwards [y] with s hs
  exact (c.mul (slice h (Ioc_subset_Icc_self (e hs)))).aestronglyMeasurable

theorem duhamel {b : ℝ → ℝ} (h : ContinuousOn u (Icc 0 T ×ˢ univ))
    (w : ContinuousOn v (Ioc 0 T ×ˢ univ))
    (d : ∀ s ∈ Ioc 0 T, ∀ x, HasDerivAt (fun t => u (t,x)) (v (s,x)) s)
    (c : Continuous φ) (k : HasCompactSupport φ) (m : ContinuousOn b (Icc 0 T))
    (l : ∀ s ∈ Ioc 0 T, (∫ x, φ x * v (s,x)) ≤ b s) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (e : s ≤ t) :
    (∫ x, φ x * u (t,x)) - (∫ x, φ x * u (s,x)) ≤ ∫ r in Ioc s t, b r := by
  have a : 0 ≤ T := hs.1.trans hs.2
  have p := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    (m.intervalIntegrable_of_Icc a) (show s ∈ uIcc 0 T by rwa [uIcc_of_le a])
  rw [uIcc_of_le a] at p
  let H := fun q => (∫ x, φ x * u (q,x)) - ∫ r in s..q, b r
  have y (q) (hq : q ∈ interior (Icc 0 T)) :
      HasDerivAt H ((∫ x, φ x * v (q,x)) - b q) q := by
    have z := mem_interior_iff_mem_nhds.mp hq
    rw [interior_Icc] at hq
    exact (Q_deriv h w d c k hq).sub
      (intervalIntegral.integral_hasDerivAt_right
        ((m.intervalIntegrable_of_Icc a).mono_set (uIcc_subset_uIcc
          (by rwa [uIcc_of_le a]) (by rw [uIcc_of_le a]; exact Ioo_subset_Icc_self hq)))
        ((m.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo q hq) (m.continuousAt z))
  have j := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (show ContinuousOn H _ from (Q_cont h c k).sub p)
    (fun _ hq => (y _ hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (y _ hq).deriv.le.trans (sub_nonpos.mpr (l _ (by
      rw [interior_Icc] at hq
      exact ⟨hq.1,hq.2.le⟩)))) hs ht e
  simp only [H,intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le e] at j
  linarith

end KacLandau.JointFisher.Angular.Full
end

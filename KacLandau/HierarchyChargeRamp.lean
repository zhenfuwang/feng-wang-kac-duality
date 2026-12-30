import KacLandau.HierarchyChargeSmall
import KacLandau.HierarchyEnergyDifference

/-! # Recovering tail bounds from ramp tests without energy continuity -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}

def ramp (s b t : ℝ) := min (b-s) (max 0 (t-s))

theorem average_le {Y : ℝ → ℝ} (tp : 0 < T) (i : IntegrableOn Y (Ioc 0 T))
    (H : ℝ → ℝ) (h : ∀ s b, 0 < s → s < b → b ≤ T →
      (∫ t in Ioc s b, Y t) ≤ (b-s) * H s) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Y t ≤ H t := by
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le).mpr i
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [j.ae_hasDerivAt_integral] with t ht u
  have a : t ∈ uIcc 0 T := by rw [uIcc_of_le tp.le]; exact Ioo_subset_Icc_self u
  have e := Difference.diff_limit (ht a 0 (by simp))
  apply le_of_tendsto e
  filter_upwards [(Difference.shift t).eventually (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds u.2))] with k hk
  have c := lt_add_of_pos_right t (radius_pos k)
  have d := (show t + radius k < T from hk).le
  have y (x) (l : x ∈ Icc 0 T) : IntervalIntegrable Y volume 0 x :=
    j.mono_set (by rw [uIcc_of_le tp.le,uIcc_of_le l.1]; exact Icc_subset_Icc_right l.2)
  have g := h t (t+radius k) u.1 c d
  rw [add_sub_cancel_left] at g
  unfold Difference.diff
  rw [intervalIntegral.integral_interval_sub_left (y _ ⟨u.1.le.trans c.le,d⟩)
    (y _ (Ioo_subset_Icc_self u)),intervalIntegral.integral_of_le c.le,
    div_le_iff₀ (radius_pos _),mul_comm (H t)]
  exact g

theorem ramp_dom {R Y : ℝ → ℝ} (hs : 0 < s) (sb : s < b) (_bt : b ≤ T)
    (i : IntegrableOn R (Ioc 0 T)) (j : IntegrableOn Y (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ Y t ∧ R t ≤ ramp s b t * Y t) :
    (∫ t in Ioc (0:ℝ) T, R t) ≤ (b-s) * ∫ t in Ioc s T, Y t := by
  have sub : Ioc s T ⊆ Ioc 0 T := Ioc_subset_Ioc hs.le le_rfl
  have l := (j.integrable.const_mul (b-s)).indicator (measurableSet_Ioc (a := s) (b := T))
  have c := integral_mono_ae i.integrable l (show R ≤ᵐ[volume.restrict (Ioc 0 T)]
      (Ioc s T).indicator (fun t => (b-s)*Y t) from by
    filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht mt
    by_cases y : s < t
    · rw [indicator_of_mem (show t ∈ Ioc s T from ⟨y,mt.2⟩)]
      exact ht.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1)
    · rw [indicator_of_notMem (show t ∉ Ioc s T from fun d => y d.1)]
      have q := ht.2
      rwa [ramp,max_eq_left (sub_nonpos.mpr (le_of_not_gt y)),min_eq_right
        (sub_nonneg.mpr sb.le),zero_mul] at q)
  rwa [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset sub,
    integral_const_mul] at c

end KacLandau.Hierarchy.Exchange
end

import KacLandau.HierarchyDirectMajorant
import KacLandau.HierarchyIdentifyRate

/-! # The two surviving interactions after removing both cutoffs -/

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

def target (X K : ℝ → ℝ) (s B t : ℝ) := ramp s B t * (-K t) - window s B t * X t

theorem adjusted_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (sp : Rows.Spatial f T v)
    (m : ∀ j, Rows.Joint (v j)) (cap : ∀ j, Cap (times T) volume (lift f (v j)) A)
    (sym : Identify.Symmetric f T v)
    {U : ℝ} (r : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U L (f t) (a t))
    (n : ℕ) (s B : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun k => adjusted γ U L f a v n s B k t)
      atTop (𝓝 (target (fun t => levelEnergy f v (n+1) t / 2)
        (interactions γ f a (n+1) (v (n+1)) v) s B t)) := by
  obtain ⟨W,_,e⟩ := boundary_small h tp info mom sp cap (n+1)
  filter_upwards [r,e,ae_restrict_mem measurableSet_Ioc,cap_bound cap (n+1),cap_bound cap (n+1+2),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1)),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1+2)),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sym (n+1)),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sym (n+1+2))]
    with t rt et ht ct dt it jt qt qt'
  have mt := (m (n+1)).at_time ht.1
  have b : Tendsto (fun k => boundary γ k (f t) (v (n+1) t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (Real.norm_eq_abs _).le.trans (et k))
      (by simpa only [Real.sqrt_zero,zero_mul] using radius_lim.sqrt.mul_const (W t))
  have u := (b.sub (source_limit rt mt it jt ct.2 dt.2)).add (correction_limit rt mt it)
  have z := split_source (d := v (n+1+2) t) rt mt it qt qt'
  rw [zero_sub,show ∀ x y : ℝ, -x+y = -(x-y) from fun _ _ => by ring,z] at u
  have l := (mass_limit (f t) it).div_const 2
  simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at l
  exact (u.const_mul (ramp s B t)).sub (l.const_mul (window s B t))

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

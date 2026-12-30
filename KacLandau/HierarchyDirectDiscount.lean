import KacLandau.HierarchyDirectHeat

/-! # The weighted lower bound with a vanishing cutoff error -/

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

def correction (γ M L : ℝ) (P : PDF Velocity) (b : Velocity → ℝ)
    (φ : Config (n+1) → ℝ) (k : ℕ) :=
  ((radius k + √(radius k)) * expense (n+1) M L + exchange γ P b (test k φ)) /
    (1+√(radius k))

theorem discount {r x y e a : ℝ} (p : 0 < r) (d : 0 ≤ a)
    (z : 0 ≤ (1+√r)*x + (1+(√r)⁻¹)*r*e + y) :
    -(a*x) ≤ a * (((r+√r)*e+y)/(1+√r)) := by
  have u : (1+(√r)⁻¹)*r = r + √r := by
    field_simp
    nlinarith [Real.sq_sqrt p.le]
  rw [u] at z
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ d
  rw [le_div_iff₀ (by positivity)]
  linarith only [z]

theorem exchange_eq (s : Good γ M L P b) (m : Measurable φ) (a : Measurable ψ)
    (i : MemLp ψ 2 (law (n+1) P.prob)) (e : φ =ᵐ[law (n+1) P.prob] ψ) :
    exchange γ P b φ = exchange γ P b ψ := by
  exact tendsto_nhds_unique tendsto_const_nhds
    (exchange_limit s (fun _ => m) a ((Strong.const i).congr (fun _ => e.symm) EventuallyEq.rfl))

variable (c : Cylinder γ T f a v n k s B) (h : SmoothSolution γ M f a)
  (mom : HighMoment γ (f 0)) (hs : 0 < s) (sb : s < B) (bt : B ≤ T)


theorem heat_bound {U : ℝ} (d : Derivatives basisAt T (c.patch h mom hs sb bt).U E)
    (m : Rows.Joint (v (n+1))) (sp : Rows.Spatial f T v)
    (r : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U L (f t) (a t)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), -heatSlice (c.patch h mom hs sb bt) E t ≤
      ramp s B t * correction γ U L (f t) (a t) (v (n+1) t) k := by
  let p := c.patch h mom hs sb bt
  filter_upwards [ae_restrict_mem measurableSet_Ioc,r,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1)),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self p.eqn.field.slices,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sections p.eqn.field d),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self c.agree] with t ht gt it lp dq eq
  rw [heat_eq c h mom hs sb bt t ht (fun i => (dq i).limit)]
  rcases lt_or_ge s t with l|l
  · have mt : Measurable (p.U t) := p.eqn.field.joint.comp measurable_prodMk_left
    have a := exchange_eq gt (test_m k mt) (test_m k (m.at_time ht.1))
      (Exchange.test_lp (f t) it k).1 (test_eq c h mom hs sb bt t (eq l))
    unfold correction
    rw [← a]
    exact discount (radius_pos k) (le_min (sub_nonneg.mpr sb.le) (le_max_left _ _))
      (weak_sign ((h.reference mom).spatial ht.1) (h.strictly_positive mom ht.1) gt
        mt (p.eqn.field.int t) lp dq (Real.sqrt_pos.mpr (radius_pos k)) k)
  have u : ramp s B t = 0 := by
    rw [ramp,max_eq_left (sub_nonpos.mpr l),min_eq_right (sub_nonneg.mpr sb.le)]
  simp [u]

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

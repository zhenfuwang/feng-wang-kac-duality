import KacLandau.HierarchyProjectionIntegral

/-! # The spatial adjoint and the error in the projected energy identity

The adjoint can be adjusted by any test in the Galerkin space.
Such adjustments give identical pairings with the solution and its
orthogonal projection. Only the size of the remaining component enters
the estimate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

namespace Frame
variable (F : Frame γ δ T f a v n m)

theorem pairing_bound {X : Type} [MeasurableSpace X] {ν : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    |∫ x, a x * b x ∂ν| ≤ √(∫ x, a x ^ 2 ∂ν) * √(∫ x, b x ^ 2 ∂ν) := by
  have e := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (μ := ν) (by simpa only [ENNReal.ofReal_ofNat] using ha)
    (by simpa only [ENNReal.ofReal_ofNat] using hb)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using e


def proj := F.sol F.coeff

def diagonal (t : ℝ) :=
  weakRate γ (f t) (a t) (F.proj t) (v (n+2) t) (F.proj t) -
    weightVariation (f t) (a t) (F.proj t) (F.proj t)

def pairing {f : Curve} (J : ℝ → Config n → ℝ) (w : ℝ → Config n → ℝ) (t : ℝ) :=
  ∫ x, J t x * w t x ∂law n (f t).prob

/-- Two evaluations of the same spatial adjoint, with the common term H
including the unchanged level n+2. -/
structure Adjoint (J : ℝ → Config n → ℝ) (H : ℝ → ℝ) : Prop where
  slice : ∀ᵐ t ∂volume.restrict (Ioc δ T), MemLp (J t) 2 (law n (f t).prob)
  actual : ∀ᵐ t ∂volume.restrict (Ioc δ T),
    ∑ i, F.coeff i t * F.Z i t = pairing (f := f) J (v n) t + H t
  projected : ∀ᵐ t ∂volume.restrict (Ioc δ T),
    F.diagonal t = pairing (f := f) J F.proj t + H t
  measurable : ∀ w ∈ ({v n, F.proj} : Set (ℝ → Config n → ℝ)),
    AEStronglyMeasurable (pairing (f := f) J w) (volume.restrict (Ioc δ T))

variable {F} {J : ℝ → Config n → ℝ} {H : ℝ → ℝ} (h : F.Adjoint J H)
include h

theorem Adjoint.loss_eq :
    F.loss F.coeff =ᵐ[volume.restrict (Ioc δ T)] fun t =>
      max 0 (pairing (f := f) J F.proj t - pairing (f := f) J (v n) t) := by
  filter_upwards [h.actual,h.projected] with t a b
  unfold loss discrepancy
  change max 0 (-(_ - F.diagonal t)) = _
  rw [a,b,neg_sub,add_sub_add_right_eq_sub]

theorem Adjoint.meas :
    AEStronglyMeasurable (F.loss F.coeff) (volume.restrict (Ioc δ T)) :=
  (aestronglyMeasurable_const.sup ((h.measurable F.proj (by simp)).sub
    (h.measurable (v n) (by simp)))).congr h.loss_eq.symm

theorem Adjoint.loss_bound (sp : Rows.Spatial f T v) :
    ∀ᵐ t ∂volume.restrict (Ioc δ T), F.loss F.coeff t ≤
      √(normSq (f t).prob (J t)) * √(F.distanceSq F.coeff t) := by
  filter_upwards [h.loss_eq,h.slice,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset
      ((Ioc_subset_Ioc F.positive.le le_rfl).trans Ioc_subset_Icc_self) (sp n)]
    with t e it ht k
  have r := F.lp F.coeff (Ioc_subset_Icc_self ht)
  rw [e]
  refine max_le (by positivity) ?_
  have d : pairing (f := f) J F.proj t - pairing (f := f) J (v n) t =
      -(∫ x, J t x * (v n t - F.proj t) x ∂law n (f t).prob) := by
    unfold pairing
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (f := fun x => J t x * v n t x) (g := fun x => J t x * F.proj t x)
      (it.integrable_mul k) (it.integrable_mul r),neg_sub]
  rw [d]
  exact (neg_le_abs _).trans (pairing_bound it (k.sub r))

end Frame

end KacLandau.Hierarchy.Bridge
end

import KacLandau.HierarchyDirectThermal

/-! # A uniform lower bound before removing the energy and spatial cutoffs -/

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

def gradients (φ : Config n → ℝ) (i : Index n) := dir (basisAt i) φ

theorem smooth_slot (p : Spatial γ P.val) (s : Slice γ M L P)
    (h : ContDiff ℝ 2 φ) (d : ∀ i, MemLp (gradients φ i) 2 volume)
    (g : 0 < δ) (k : ℕ) (i : Fin (n+1)) :
    (∫ x, cost γ P (test k φ) i x ∂law (n+1) P.prob) ≤
      (1+δ) * (∫ x, sector γ P k φ (gradients φ) i x ∂law (n+1) P.prob) +
      (1+δ⁻¹) * radius k * (price i M L * L) := by
  have o := (show γ+2 ≤ 6 by linarith [s.hi]).trans (momentOrder_ge γ)
  have r := mp_eval P.prob i
  have y := r.integrable_comp_of_integrable (s.lower_int o)
  have a := ((sector_eq p k h.continuous.measurable d i).1.const_mul (1+δ))
  have z := (y.const_mul (radius k * price i M L)).const_mul (1+δ⁻¹)
  have u := cost_int p (test_two k h) (cutoff_compact k).mul_right i
  refine (integral_mono u (a.fun_add z) (fun x =>
    (test_cost p h g k i x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (charge_control p s i k (φ x) x) (by positivity))))).trans ?_
  rw [integral_add a z,integral_const_mul,integral_const_mul,integral_const_mul]
  refine add_le_add le_rfl ?_
  have b := price_nn s i
  have c := radius_pos k
  rw [mul_assoc (1+δ⁻¹),mul_assoc (radius k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((mp_int r (s.lower_int o)).trans_le (s.lower_le o)) b) c.le)
    (by positivity)

theorem smooth_sign (p : Spatial γ P.val) (y : ∀ x, 0 < P x) (s : Good γ M L P b)
    (h : ContDiff ℝ 2 φ) (d : ∀ i, MemLp (gradients φ i) 2 volume)
    (g : 0 < δ) (k : ℕ) :
    0 ≤ (1+δ) * thermal γ P k φ (gradients φ) +
      (1+δ⁻¹) * radius k * expense (n+1) M L + exchange γ P b (test k φ) := by
  simp only [thermal,expense,exchange,mul_sum,← sum_add_distrib]
  exact sum_nonneg fun i _ =>
    (slot_sign p y s (test_two k h) (cutoff_compact k).mul_right i).trans
      (add_le_add (smooth_slot p s.density h d g k i) le_rfl)

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end

import KacLandau.Admissible
import KacLandau.Terminal

/-!
# The integrated backward identity of §2.1

The scalar pairing of the backward observable with the product density
has a time derivative integrable down to s = 0.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Duality

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble} {n k : ℕ}

def pairing (γ T : ℝ) (f : Curve) (w : Test (Config n)) :=
  (collisions γ n).backward T (tensorCurve n f) w

theorem trace (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (w : Test (Config n)) :
    DualTrace T (fun s => (f s).prob) (fun s => collisionKernel γ (f s) (a s))
      (fun s => score (f s) (a s)) (F n T).prob w (pairing γ T f w) := by
  have d := (h.reference moment).toRegular
  have r := (sys.master h.lower h.upper p).selected h.lower h.upper
    (h.normal 0 le_rfl) h.one h.initial_cap n T (right_mem_Icc.mpr p.le)
  refine (d.flow (T := T) h.lower h.upper n).trace
    (master_consistent h.lower h.upper n).dense ?_ w (r.dual w)
  filter_upwards [((h.reference moment).pair_estimate info moment p).support] with s ds hs
  exact tensor_defect γ (f s) (a s) (d.profile hs.1) (ae_of_all _ (d.supp hs.1)) (ds hs) n

theorem control (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    IntegrableOn (fun s => 1 + 49 * cost γ (f s)) (Ioo 0 T) ∧
    ∀ᵐ s, s ∈ Ioo 0 T → Control (f s).prob (collisionKernel γ (f s) (a s))
      (score (f s) (a s)) (1 + 49 * cost γ (f s)) := by
  have d := (h.reference moment).toRegular
  have v := (h.reference moment).pair_estimate info moment p
  have i : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 T) := integrableOn_const measure_Ioo_lt_top.ne
  refine ⟨Integrable.add i (Integrable.const_mul v.time _), ?_⟩
  filter_upwards [v.support,v.space] with s ds is hs
  exact collision_control (v.marginal s hs.1) (d.zero_mass hs.1)
    (ae_of_all _ (d.supp hs.1)) (ds hs) ((d.profile hs.1).meas γ) (is hs)

variable (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
include h sys info moment p

theorem derivative_integrable (w : Test (Config n)) :
    IntervalIntegrable (deriv (pairing γ T f w)) volume 0 T := by
  obtain ⟨i,c⟩ := control h info moment p
  have r := trace h sys info moment p w
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le p.le).mpr
  refine (i.integrable.const_mul 64).mono' (measurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae r.dual,
    ae_restrict_of_ae c] with s hs ds cs
  rw [Real.norm_eq_abs]
  exact ds hs (fun _ => 64 * (1 + 49 * cost γ (f s))) continuous_const (cs hs).crude

/-- The product expectation minus the marginal expectation. The factor
2 B^k undoes the affine normalization in terminalTest. -/
theorem identity (hn : k ≤ n) {φ : Velocity → ℝ} (d : Continuous φ)
    {B : ℝ} (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    (∫ v, φ v ∂(f T).prob)^k -
      (∫ y, ∏ i, φ (y i) ∂((F n T).marginal (f T) k).prob) =
    2 * B^k * ∫ s in (0:ℝ)..T, deriv (pairing γ T f (terminalTest hn d bp b)) s := by
  have r := trace h sys info moment p (terminalTest hn d bp b)
  have u := (Article.finite_system h sys p (right_mem_Icc.mpr p.le) n).2.1
  have i := terminal_expect (μ := (F n T).prob) hn
    (fun e => (F n T).block (f T) u e.injective) d b
  have j := terminal_expect (μ := law n (f T).prob) hn
    (fun e => mp_block (f T).prob e.injective) d b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.le r.cont
    (fun s hs => (r.diff s hs).hasDerivAt) (derivative_integrable h sys info moment p _),
    r.terminal, r.initial, test_expect, test_expect, i, j]
  unfold iid
  rw [integral_fintype_prod_eq_pow φ, Fintype.card_fin]
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0),
    mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0), add_sub_add_right_eq_sub]

end KacLandau.Duality
end

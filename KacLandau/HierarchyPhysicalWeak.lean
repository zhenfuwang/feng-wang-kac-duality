import KacLandau.HierarchyPhysicalForce
import KacLandau.HierarchyPhysicalProbeRamp

/-! # The distributional hierarchy on positive time intervals -/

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
open scoped NNReal
open Bridge.Moll

namespace Physical


/-- Test the PDE against compact spatial functions and time ramps
multiplied by an absolutely continuous cutoff. The ramp may be nonzero
at the terminal time. The last summand differentiates the cutoff. -/
def Weak (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  ∀ n, ∃ g : ℝ → Config (n+1) → ℝ, Rows.Joint g ∧ Represents γ T f a v g ∧
    ∀ η ξ : ℝ → ℝ, AbsolutelyContinuousOnInterval η 0 T →
      (∀ᵐ t ∂times T, HasDerivAt η (ξ t) t) →
      (∃ δ > 0, ∀ t ≤ δ, η t = 0 ∧ ξ t = 0) →
      (∃ B, ∀ t, ‖ξ t‖ ≤ B) →
      ∀ ψ : Config (n+1) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      Trace.Ramps T (fun t => ∫ x, η t * v (n+1) t x * ψ x)
        (fun t => action basisAt (fun i j => block γ f i j t) 0
          (fun x => η t * g t x +
            (∑ l, cBar γ (f t).val (x l)) * (η t * v (n+1) t x) + ξ t * v (n+1) t x)
          (fun x => η t * v (n+1) t x) ψ) 0

theorem loc_sum {u v : ℝ → Config n → ℝ} (p : LocalField T u) (q : LocalField T v) :
    LocalField T (fun t x => u t x + v t x) := by
  refine ⟨fun t => (p.slices t).add (q.slices t),fun ψ h k => ?_⟩
  simp only [mul_add]
  exact (p.on_compact ψ h k).add (q.on_compact ψ h k)

open PhysicalProbe

def rise (s t : ℝ) := ramp (s/2) s t / (s - s/2)
def speed (s t : ℝ) := window (s/2) s t / (s - s/2)

theorem rise_ac (s T : ℝ) : AbsolutelyContinuousOnInterval (rise s) 0 T :=
  by
    have h : AbsolutelyContinuousOnInterval (ramp (s/2) s) 0 T :=
      (ramp_lip _ _).lipschitzOnWith.absolutelyContinuousOnInterval
    have q : AbsolutelyContinuousOnInterval (fun _ => (s-s/2)⁻¹) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [show rise s = ramp (s/2) s * (fun _ => (s-s/2)⁻¹) from funext fun t =>
      div_eq_mul_inv _ _]
    exact h.mul q

theorem rise_derivative (hs : 0 < s) (T : ℝ) :
    ∀ᵐ t ∂times T, HasDerivAt (rise s) (speed s t) t := by
  have e (r : ℝ) : ∀ᵐ t ∂times T, t ≠ r :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [e (s/2),e s] with t l r
  exact (ramp_deriv (half_lt_self hs) l r).div_const _

theorem rise_off (hs : 0 < s) (t : ℝ) (ht : t ≤ s/2) : rise s t = 0 ∧ speed s t = 0 := by
  simp only [rise,speed,ramp_zero (half_lt_self hs) ht,window_zero ht,zero_div,and_self]

theorem rise_on (hs : 0 < s) (ht : s < t) : rise s t = 1 ∧ speed s t = 0 := by
  have q : window (s/2) s t = 0 := indicator_of_notMem (fun h => ht.not_ge h.2) _
  rw [rise,speed,ramp,min_eq_left ((sub_le_sub ht.le le_rfl).trans (le_max_right _ _)),
    div_self (sub_pos.mpr (half_lt_self hs)).ne',q,zero_div]
  exact ⟨rfl,rfl⟩

theorem rise_bound (hs : 0 < s) (t : ℝ) : ‖rise s t‖ ≤ 1 := by
  have p := sub_pos.mpr (half_lt_self hs)
  have y := ramp_bounds (half_lt_self hs) t
  rw [rise,Real.norm_eq_abs,abs_of_nonneg (div_nonneg y.1 p.le),div_le_iff₀ p,one_mul]
  exact y.2

theorem speed_bound (hs : 0 < s) (t : ℝ) : ‖speed s t‖ ≤ 1 / (s - s/2) := by
  have p := sub_pos.mpr (half_lt_self hs)
  have y := window_bounds (s/2) s t
  rw [speed,Real.norm_eq_abs,abs_of_nonneg (div_nonneg y.1 p.le)]
  exact div_le_div_of_nonneg_right y.2 p.le

end Physical

end KacLandau.Hierarchy.Exchange
end

import KacLandau.JointFullSmooth

/-! # Radial rates with bounded logarithmic derivative -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier


abbrev rateAt (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Fin n) := Barrier.rate γ ε χ (i,j,0,0)

/-- Logarithmic derivative bound on the angular frequency, before multiplication by r². -/
structure Frequency (γ ε : ℝ) (χ : ℝ → ℝ) (n : ℕ) : Prop where
  smooth : ∀ i j : Fin n, ContDiff ℝ 2 (rateAt γ ε χ i j)
  nn : ∀ (i j : Fin n) x, 0 ≤ rateAt γ ε χ i j x
  slope : ∀ (i j : Fin n) x, z i j x ≠ 0 → ∃ u : ℝ, -3 ≤ u ∧ u ≤ 1 ∧
    ∀ k c, grad (rateAt γ ε χ i j) x k c =
      rateAt γ ε χ i j x * (u * dz i j k * z i j x c / ‖z i j x‖ ^ 2)

theorem invariant (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Fin n) (a b : Axis) (s : ℝ) (x) :
    rateAt γ ε χ i j (collide i j a b s x) = rateAt γ ε χ i j x := by
  simp only [rateAt,Barrier.rate,rel,relative,norm_turn]

def localLoss (q : Config n → ℝ) (l : Label n) (f : Config n → ℝ) :=
  form (tangent l f) (fun y => q y * tangent l f y)

theorem local_cont (q : Config n → ℝ) (r : ContDiff ℝ 1 q) (l : Label n)
    (d : ContDiff ℝ 2 f) : Continuous (localLoss q l f) := by
  have v := Root.Uniqueness.tangent_diff l d
  have a := v.continuous_fderiv one_ne_zero
  have b := (r.mul v).continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun _ _ =>
    (a.clm_apply continuous_const).mul (b.clm_apply continuous_const)

theorem local_slot (q : Config n → ℝ) (s : ContDiff ℝ 1 q) (x : Config n) (u : ℝ)
    (r : i ≠ j) (e : z i j x ≠ 0) (b : 0 ≤ q x)
    (k : ∀ l c, grad q x l c = q x * (u * dz i j l * z i j x c / ‖z i j x‖ ^ 2))
    (d : ContDiff ℝ 1 g) :
    q x / ‖z i j x‖ ^ 2 * (2 * J i j g x - u^2/2 * g x ^ 2) ≤
      form g (fun y => q y * g y) x := by
  have z' : 0 < power i j u x := Real.rpow_pos_of_pos (norm_pos_iff.mpr e) _
  have l := mul_le_mul_of_nonneg_left (slot_total u r e d) (div_nonneg b z'.le)
  refine le_trans (le_of_eq ?_) (l.trans_eq ?_)
  · field_simp
  symm
  rw [form,form,mul_sum]
  refine sum_congr rfl fun j' _ => ?_
  obtain ⟨m,a⟩ := j'
  have h := power_derivative i j u e m a
  have t := k m a
  unfold grad dir at t
  unfold dir at h ⊢
  rw [fderiv_fun_mul (s.differentiable one_ne_zero x) (d.differentiable one_ne_zero x),
    fderiv_fun_mul (power_diff _ _ _ e) (d.differentiable one_ne_zero x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,h,t]
  field_simp

end KacLandau.JointFisher.Angular.Full
end

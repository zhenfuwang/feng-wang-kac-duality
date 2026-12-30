import KacLandau.WeakLimit

/-!
# Positive-time smoothing for reversible steps

For a bounded Hilbert sequence with ⟪xᵢ₊₁,xⱼ⟫ = ⟪xᵢ,xⱼ₊₁⟫ the squared norms
form a convex sequence. Its second difference is exactly ‖xᵢ₊₂ − xᵢ‖².
Averaging twice bounds the two-step difference by 2‖x₀‖/(i+1). Two steps
are important here since reversibility alone allows negative spectrum.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Parabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x : ℕ → H} {B : ℝ}

structure Symmetric (x : ℕ → H) : Prop where
  bounded : ∃ A : ℝ, ∀ k, ‖x k‖ ≤ A
  shift : ∀ i j, ⟪x (i+1),x j⟫ = ⟪x i,x (j+1)⟫

def jump (x : ℕ → H) (k : ℕ) := x (k+2) - x k

def loss (x : ℕ → H) (k : ℕ) := ‖x k‖^2 - ‖x (k+1)‖^2

namespace Symmetric

theorem tail (h : Symmetric x) (m : ℕ) : Symmetric (fun k => x (k+m)) := by
  obtain ⟨A,a⟩ := h.bounded
  refine ⟨⟨A,fun _ => a _⟩,fun i j => ?_⟩
  simpa only [Nat.add_right_comm _ 1 m] using h.shift (i+m) (j+m)

theorem difference (h : Symmetric x) : Symmetric (jump x) := by
  obtain ⟨A,a⟩ := h.bounded
  refine ⟨⟨A+A,fun k => (norm_sub_le _ _).trans (add_le_add (a _) (a _))⟩,fun i j => ?_⟩
  simp only [jump,inner_sub_left,inner_sub_right,
    show i+1+2 = i+2+1 from by omega,show j+1+2 = j+2+1 from by omega,h.shift]

theorem gap (h : Symmetric x) (k : ℕ) :
    loss x k - loss x (k+1) = ‖jump x k‖^2 := by
  rw [jump,norm_sub_sq_real,h.shift (k+1) k,real_inner_self_eq_norm_sq]
  unfold loss
  ring

theorem decreasing (h : Symmetric x) : Antitone (loss x) :=
  antitone_nat_of_succ_le fun k => sub_nonneg.mp ((h.gap k).symm ▸ sq_nonneg _)

theorem loss_nn (h : Symmetric x) (k : ℕ) : 0 ≤ loss x k := by
  by_contra! y
  obtain ⟨A,a⟩ := h.bounded
  obtain ⟨m,e⟩ := exists_nat_gt (A^2 / -loss x k)
  rw [div_lt_iff₀ (neg_pos.mpr y)] at e
  have z (i : ℕ) : (i:ℝ) * -loss x k ≤ ‖x (k+i)‖^2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have g := h.decreasing (Nat.le_add_right k i)
      rw [loss] at g
      push_cast
      rw [← Nat.add_assoc]
      linarith
  exact e.not_ge ((z m).trans (pow_le_pow_left₀ (norm_nonneg _) (a _) 2))

theorem norm_anti (h : Symmetric x) : Antitone fun k => ‖x k‖^2 :=
  antitone_nat_of_succ_le fun k => sub_nonneg.mp (h.loss_nn k)

private theorem cost {f g : ℕ → ℝ} (a : Antitone g) (b : ∀ j, 0 ≤ f j)
    (e : ∀ j, f j - f (j+1) = g j) (i k : ℕ) :
    (k+1:ℝ) * g (i+k) ≤ f i := by
  suffices (k+1:ℝ) * g (i+k) + f (i+k+1) ≤ f i by linarith [b (i+k+1)]
  induction k with
  | zero => simp [← e]
  | succ k ih =>
    have t := mul_le_mul_of_nonneg_left (a (Nat.le_succ (i+k)))
      (show 0 ≤ (k+1:ℝ) by positivity)
    push_cast
    rw [← Nat.add_assoc]
    linarith [e (i+k+1)]

theorem first (h : Symmetric x) (k : ℕ) :
    (k+1:ℝ) * loss x k ≤ ‖x 0‖^2 := by
  simpa using cost h.decreasing (fun j => sq_nonneg ‖x j‖) (fun _ => rfl) 0 k

theorem second (h : Symmetric x) (j k : ℕ) :
    (k+1:ℝ) * ‖jump x (j+k)‖^2 ≤ loss x j :=
  cost h.difference.norm_anti h.loss_nn h.gap j k

theorem smoothing (h : Symmetric x) (k : ℕ) :
    (k+1:ℝ) * ‖jump x k‖ ≤ 2 * ‖x 0‖ := by
  let j := k / 2
  have u : k+1 ≤ 2*(j+1) := by unfold j; omega
  have v : k+1 ≤ 2*(k-j+1) := by unfold j; omega
  have e : j+(k-j) = k := by unfold j; omega
  have y := h.second j (k-j)
  rw [e] at y
  have s : (k+1:ℝ)^2 ≤ (2*(j+1:ℝ)) * (2*((k-j:ℕ)+1:ℝ)) := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast u) (by exact_mod_cast v) (by positivity) (by positivity)
  have b := (mul_le_mul_of_nonneg_left y (show 0 ≤ (j+1:ℝ) by positivity)).trans (h.first j)
  have w := mul_le_mul_of_nonneg_right s (sq_nonneg ‖jump x k‖)
  have z : ((k+1:ℝ) * ‖jump x k‖)^2 ≤ (2 * ‖x 0‖)^2 := by linarith
  exact le_of_sq_le_sq z (by positivity)

end Symmetric

end KacLandau.Parabolic
end

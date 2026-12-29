import KacLandau.Absorb

/-! # The weighted local estimate and its integral -/

noncomputable section
open MeasureTheory
namespace KacLandau

def errorCost (B η : ℝ) := 1418 * B + 216 * B ^ 2 / η + 2 * (1152 * B ^ 2 / η)

theorem errorCost_pos {B η : ℝ} (h : 0 < B) (d : 0 < η) : 0 < errorCost B η := by
  unfold errorCost; positivity

namespace Window

variable {γ M N : ℝ} (w : Window γ) (b : Offset) (P : PDF Velocity)

def exchange (v : Velocity) :=
  (w.W v * contract (aBar γ P.val v) (second (b.e P) v) -
    (adjoint γ P.val w.W v + w.W v * cBar γ P.val v) * b.e P v) -
  2 * (w.W v * P v * b.react γ P v +
    (w.W v * b.e P v + P v * b.tr P w.W v) * cBar γ P.val v)

variable {P} (s : Slice γ M N P) (a : Third P.val) (e : NormalEnergy P) (v : Velocity)
include a

theorem exchange_zero (d : Spatial γ P.val) : NullIntegral (w.exchange b P) :=
  (d.zero_diffusion w.W_test (b.e_test a)).sub ((b.zero_c P w.W d w.W_test).smul _)

theorem balance (d : Spatial γ P.val) :
    w.W v * b.de P (landau γ P.val) v =
      w.exchange b P v + (adjoint γ P.val w.W v * b.e P v -
      2 * (w.W v * b.g P v * b.loss γ P v) + w.W v * b.stretch γ P v +
      cBar γ P.val v * w.W v * ((b.g P v + P v) * b.S P v) +
      2 * (cBar γ P.val v * P v * b.tr P w.W v)) := by
  rw [b.evo v a d,exchange,Offset.e]
  ring

include s e

theorem production_local {η : ℝ} (r : 0 < η) :
    w.W v * b.de P (landau γ P.val) v + 2 * coercivity γ M * w.J b P v ≤
      w.exchange b P v + (3 * η * w.total b P v + errorCost (budget M N) η *
        (w.L b P v + momentDensity γ P v)) := by
  have d : Spatial γ P.val := ⟨a.toProfile,s.lo,s.hi⟩
  have q := w.loss_le b v s d e
  have l : adjoint γ P.val w.W v * b.e P v ≤ 1416 * budget M N * w.L b P v :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (s.adj_le a.toProfile v w))
      (b.e_nn _ _)).trans_eq (mul_assoc _ _ _)
  have j := w.J_nn b P v
  have k := w.K_nn b P v
  have z := w.L_nn b P v
  have m := momentDensity_nn γ P v
  have u := sq_young r (add_nonneg j k) z (by positivity) (w.stretch_sq b s a.toProfile v)
  have t := sq_young r (add_nonneg j z) m (by positivity) (w.reaction_sq b s a.toProfile v)
  have c := w.reaction_le b s a.toProfile v
  rw [w.balance b a v d,total,errorCost]
  have h := s.budget_pos
  linarith only [q,l,u,t,c,mul_nonneg r.le k,mul_nonneg r.le z,
    mul_nonneg h.le m,mul_nonneg (div_nonneg (by positivity : 0 ≤ 216 * budget M N ^ 2) r.le) m,
    mul_nonneg (div_nonneg (by positivity : 0 ≤ 1152 * budget M N ^ 2) r.le) z]

theorem production {η : ℝ} (r : 0 < η) {u : Velocity → ℝ} (p : ShortTest u)
    (hu : ∀ v, u v = landau γ P.val v) :
    (∫ v, w.W v * b.de P u v) + 2 * coercivity γ M * (∫ v, w.J b P v) ≤
      3 * η * (∫ v, w.total b P v) + errorCost (budget M N) η *
        ((∫ v, w.L b P v) + ∫ v, br (momentOrder γ) v ∂P.prob) := by
  have d : Spatial γ P.val := ⟨a.toProfile,s.lo,s.hi⟩
  have m : Integrable (momentDensity γ P) := P.expect_int.mp s.int
  have y : Rapid (b.de P u) := by
    rw [show b.de P u = _ from funext (b.de_eq P u)]
    exact (rapid_sum Finset.univ (h := fun k v => 2 * b.p P k v * dx k u v)
      (fun k _ => ((growth_const _).mul_rapid (b.p_rap k a.toProfile)).mul (p.r₁ k))).sub
      ((b.S_rap a.toProfile).mul p.r)
  have k := (w.W_test.g.mul_rapid y).integrable
  have j := (w.J_int b a.toProfile).const_mul (2 * coercivity γ M)
  have t := (w.total_int b a.toProfile).const_mul (3 * η)
  have z := (w.L_int b a.toProfile).fun_add m
  have h := (w.exchange_zero b a d).le (k.fun_add j)
    (t.fun_add (z.const_mul (errorCost (budget M N) η)))
    (by rw [funext hu]; exact w.production_local b s a e · r)
  rw [integral_add k j,integral_add t (z.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (w.L_int b a.toProfile) m] at h
  rw [P.expect]
  exact h

end Window
end KacLandau
end

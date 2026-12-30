import KacLandau.JointFisherJets

/-! # Variational Fisher information in common-velocity directions -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open Finset
variable (γ : ℝ) (m k : ℕ)
variable {u : Velocity} {f g f' g' : Config n → ℝ}

def payoff (f g : Config n → ℝ) (x : Config n) := 2 * g x - (f x)^2

theorem concave (A : Mix (Label n) (Config n)) (f g : Config n → ℝ) (x) :
    A.apply (payoff f g) x ≤ payoff (A.apply f) (A.apply g) x := by
  let c := A.apply f x
  let w (y : Config n) := 2 * g y - 2*c*f y + c^2
  have e : A.apply w x = 2 * A.apply g x - 2*c*A.apply f x + c^2 := by
    unfold Mix.apply
    simp only [mul_add,mul_sum]
    rw [add_sub_add_comm,add_right_comm _ _ (c^2),← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by unfold Jump.delta w; ring
  refine (A.order (g := w) (fun y => ?_) x).trans_eq ?_
  · unfold payoff w
    nlinarith [sq_nonneg (c - f y)]
  rw [e]
  unfold c payoff
  ring

theorem bound (A : Mix (Label n) (Config n)) {C : ℝ} (h : ∀ y, ‖f y‖ ≤ C) (x) :
    ‖A.apply f x‖ ≤ C := by
  have e (r : ℝ) : A.apply (fun _ => r) x = r := by
    simp [Mix.apply,Jump.delta,← two_mul]
  simp only [Real.norm_eq_abs,abs_le] at h ⊢
  exact ⟨(e _).ge.trans (A.order (fun y => (h y).1) x),
    (A.order (fun y => (h y).2) x).trans_eq (e _)⟩

theorem Jet.cont (h : Jet u f g) : Continuous (payoff f g) := by
  have c : Continuous g := by
    rw [← funext h.applied]
    exact (h.smooth.continuous_fderiv (by decide)).clm_apply continuous_const
  exact (continuous_const.mul c).sub (h.smooth.continuous.pow 2)

theorem Jet.compact (h : Jet u f g) : HasCompactSupport (payoff f g) := by
  have c : HasCompactSupport g := by
    rw [← funext h.applied]
    exact h.support.fderiv_apply ℝ _
  exact (c.comp_left (g := fun z => 2 * z) (by simp)).sub
    (h.support.comp_left (g := fun z => z^2) (by simp))

theorem Jet.int (h : Jet u f g) (P : PDF (Config n)) : Integrable (payoff f g) P.prob :=
  h.cont.integrable_of_hasCompactSupport h.compact

structure Probe (u : Velocity) (n : ℕ) where
  test : Config n → ℝ
  slope : Config n → ℝ
  ok : Jet u test slope

end JointFisher.Center

open JointFisher.Center

/-- Joint Fisher information differentiated in the direction that
increments all velocities by the same vector. The tests can depend
on the entire configuration, including the relative velocities. -/
def PDF.shiftFisher (P : PDF (Config n)) (u : Velocity) : ENNReal :=
  ⨆ v : Probe u n, ENNReal.ofReal (∫ x, payoff v.test v.slope x ∂P.prob)

theorem JointFisher.Center.Jet.le {u : Velocity} {f g : Config n → ℝ}
    (h : Jet u f g) (b : P.shiftFisher u ≠ ⊤) :
    (∫ x, payoff f g x ∂P.prob) ≤ (P.shiftFisher u).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal b).mp (le_iSup (fun v : Probe u n =>
    ENNReal.ofReal (∫ x, payoff v.test v.slope x ∂P.prob)) ⟨f,g,h⟩)

end KacLandau
end

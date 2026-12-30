import KacLandau.ParabolicStrong
import KacLandau.ParabolicCore

/-!
# Distributional powers of the regularized generator in L²

The strong time derivatives coincide with all distributional powers of
the regularized spatial operator at every positive time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {F : ℝ → PDF E} {M : ℝ} {V : ℕ → ℝ → Space E}

theorem Strong.test_deriv (u : Strong M F V) (r : ℕ) {t : ℝ} (p : 0 < t)
    {φ : E → ℝ} (i : MemLp φ 2) :
    HasDerivAt (fun s => ∫ x, V r s x * φ x) (∫ x, V (r+1) t x * φ x) t := by
  simp_rw [← hilbert_pair _ i]
  simpa only [inner_zero_right,zero_add] using
    (u.derivative r t p).inner ℝ (hasDerivAt_const t (i.toLp φ))

theorem Strong.expect (u : Strong M F V) {t : ℝ} (p : 0 < t) (φ : E → ℝ) :
    (∫ x, φ x ∂(F t).prob) = ∫ x, V 0 t x * φ x := by
  rw [(F t).expect]
  exact integral_congr_ae ((u.density t p).symm.mono fun _ hx => congrArg (· * _) hx)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] {L : Generator E} {P : PDF E}

def Core (L : Generator E) : Prop :=
  ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ContDiff ℝ ∞ (L φ) ∧ HasCompactSupport (L φ)

def Powers (L : Generator E) (V : ℕ → ℝ → Space E) : Prop :=
  ∀ r t, 0 < t → ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, V (r+1) t x * φ x) = ∫ x, V r t x * L φ x

theorem Strong.powers (u : Strong M F V) (d : Core L) (b : ∀ T : ℝ, BoundedWeak L T P F) :
    Powers L V := by
  intro r t p φ a k
  have i : MemLp φ 2 := a.continuous.memLp_of_hasCompactSupport (μ := volume) k
  have z := u.test_deriv r p i
  induction r generalizing t with
  | zero =>
    have e := (((b (t+1)).equation φ (a.of_le (by norm_cast)) k).2 t
      ⟨p,lt_add_one _⟩).2
    rw [u.expect p] at e
    exact z.unique (e.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds p] with s hs
      exact (u.expect hs φ).symm))
  | succ r ih =>
    obtain ⟨e,v⟩ := d φ a k
    have w := u.test_deriv r p (e.continuous.memLp_of_hasCompactSupport v)
    exact z.unique (w.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds p] with s hs
      exact ih s hs (u.test_deriv r hs i)))

open Barrier

theorem regularized_core {ε : ℝ} (γ : ℝ) (p : 0 < ε) {χ : ℝ → ℝ}
    (c : ContDiff ℝ ∞ χ) (z : ∀ r ≤ 1, χ r = 0) (n : ℕ) :
    Core (regularized γ ε χ n) :=
  fun _ d k => ⟨regularized_smooth _ p c z d,
    regularized_compact _ _ _ (d.of_le (by norm_cast)) k⟩

end KacLandau.Parabolic
end

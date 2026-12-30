import KacLandau.ParabolicSpaceCut

/-! # Local regularity of every power of the viscous master operator -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {V : ℕ → ℝ → Space (Config n)} {t : ℝ}

theorem main_smooth (γ : ℝ) (c : SmoothRate γ ε χ n) (i j : Index n) :
    ContDiff ℝ ∞ (mainMatrix γ ε χ i j) :=
  contDiff_const.add (contDiff_const.mul ((entry_smooth γ c i).2 j))

theorem rhs_regular (γ : ℝ) (c : SmoothRate γ ε χ n) (d : CoreTest θ) :
    CoreTest (regularized γ ε χ n θ) :=
  ⟨regularized_all c d.smooth,regularized_compact γ ε χ d.two d.compact⟩

set_option maxHeartbeats 800000 in
theorem power_local (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (r : ℕ) (pw : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, V (r+1) t x * φ x) = ∫ x, V r t x * regularized γ ε χ n φ x)
    (d : CoreTest θ) (a : CoreTest g) (b : ∀ x, 0 ≤ g x)
    (eq : ∀ x ∈ tsupport θ, g =ᶠ[𝓝 x] fun _ => 1) :
    EquilibriumEq (matrix γ ε χ g)
      (fun i x => extra (mainMatrix γ ε χ) (driftEntry γ ε χ) θ i x * V r t x)
      (fun x => θ x * V (r+1) t x - regularized γ ε χ n θ x * V r t x)
      (fun x => θ x * V r t x) := by
  intro ψ h
  have y := pw _ (h.mul d.smooth).smooth (h.mul d.smooth).compact
  have s := matrix_diffusion γ p c nn a b
  have Z := extra_test d (main_smooth γ c) (fun i => (entry_smooth γ c i).1)
  have q : (∫ x, θ x * V (r+1) t x * ψ x) =
      (∫ x, V r t x * regularized γ ε χ n (fun x => θ x * ψ x) x) := by
    refine Eq.trans ?_ y
    exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
  have j' : Integrable (fun x => V r t x * regularized γ ε χ n
      (fun x => θ x * ψ x) x) :=
    (Lp.memLp (V r t)).integrable_mul (rhs_regular γ c (h.mul d.smooth)).lp
  simp only [sub_mul]
  rw [integral_sub (pair_int (localized_mul (Lp.memLp _) d) h)
    (pair_int (localized_mul (Lp.memLp (V r t)) (rhs_regular γ c d)) h),q,
    ← integral_sub j'
      (pair_int (localized_mul (Lp.memLp (V r t)) (rhs_regular γ c d)) h),
    ← split_terms _ _ _ (localized_mul (Lp.memLp (V r t)) d)
      (fun i => localized_mul (Lp.memLp (V r t)) (Z i)) h s.smooth]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [regularized_expansion _ _ _ (h.mul d.smooth),regularized_expansion _ _ _ d,
    product_expansion _ _ d h,mul_add,mul_assoc (applyMatrix _ _ θ x),add_sub_right_comm]
  have j (i m : Index n) : matrix γ ε χ g i m x * θ x = mainMatrix γ ε χ i m x * θ x := by
    by_cases l : θ x = 0
    · simp [l]
    simp only [mainMatrix,matrix,(eq x (subset_tsupport _ l)).eq_of_nhds]
  simp only [Finset.mul_sum,mul_add]
  rw [show V r t x * (applyMatrix (mainMatrix γ ε χ) (driftEntry γ ε χ) θ x * ψ x) -
        applyMatrix (mainMatrix γ ε χ) (driftEntry γ ε χ) θ x * (V r t x * ψ x) = 0 by ring,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc (matrix _ _ _ _ _ _ x),j]
    ring
  ring

theorem finite_orders (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (r k : ℕ) (pw : ∀ j < r+k, ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, V (j+1) t x * φ x) = ∫ x, V j t x * regularized γ ε χ n φ x)
    (d : CoreTest θ) : Order k (fun x => θ x * V r t x) := by
  induction k generalizing θ r with
  | zero => exact localized_mul (Lp.memLp _) d
  | succ k ih =>
    obtain ⟨g,a,b,e⟩ := neighborhood d.compact
    have m := matrix_diffusion γ p c nn a b
    have q := power_local (V := V) (t := t) p c nn r (pw r (by omega)) d a b e
    have y {θ : Config n → ℝ} (f : CoreTest θ) := ih r (fun j l => pw j (by omega)) f
    refine q.bootstrap m (y d) (fun i => y (extra_test d (main_smooth γ c)
      (fun i => (entry_smooth γ c i).1) i)) ?_
    have v := (ih (r+1) (fun j l => pw j (by omega)) d).add
      ((y (rhs_regular γ c d)).mul (contDiff_const (c := (-1:ℝ))))
    simpa only [neg_one_mul,← sub_eq_add_neg] using v

theorem spatial_orders (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (pw : Powers (regularized γ ε χ n) V) (ht : 0 < t)
    (r k : ℕ) (d : CoreTest θ) : Order k (fun x => θ x * V r t x) :=
  finite_orders (V := V) (t := t) p c nn r k (fun j _ => pw j t ht) d

end KacLandau.Parabolic.Interior
end

import KacLandau.EntropyRootCut

/-!
# From the weak logarithmic score to localized derivatives of the square root

Testing the logarithmic identity with a single field divided by the
collision rate yields a weak derivative of the localized density.
The square-root chain rule then applies without a positivity hypothesis.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {v : ScoreSpace g} (k : ℕ) (l : Label n)

theorem single (w : WeakScore γ g v) {φ : Config n → ℝ}
    (d : ContDiff ℝ 1 φ) (h : HasCompactSupport φ)
    (b : ∀ x, x ∈ tsupport φ → radius k ≤ ‖rel l x‖) :
    (∫ x, g x * (v.ofLp l x * (weight γ l x * φ x))) =
      -∫ x, g x * (fullRate γ l x * tangent l φ x) := by
  let u : Field n k := {
    val := fun j => if j = l then φ else 0
    smooth := fun j => by split <;> [exact d; exact contDiff_const]
    compact := fun j => by split <;> [exact h; simp [HasCompactSupport]]
    away := fun j x => by by_cases p : j = l <;> simp [p]; exact b x }
  have a := w k u
  unfold Field.linear at a
  rw [Finset.sum_eq_single l,Finset.sum_eq_single l] at a
  · simp only [g.expect,Field.test,Field.source,u,ite_true,mul_neg,integral_neg] at a
    exact a
  · intro j _ hj
    simp [Field.source,u,hj,tangent]
  · simp
  · intro j _ hj
    simp [Field.test,u,hj]
  simp

def density (k : ℕ) (l : Label n) (g : PDF (Config n)) (x : Config n) :=
  localize k l x ^ 2 * g x

def derivative (γ : ℝ) (k : ℕ) (l : Label n) (g : PDF (Config n))
    (v : ScoreSpace g) (x : Config n) :=
  (localize k l x * divide γ k l x) * (g x * v.ofLp l x)

theorem local_weak (w : WeakScore γ g v) :
    WeakAngular l (density k l g) (derivative γ k l g v) := by
  intro u d h
  let b (x : Config n) := divide γ k l x ^ 2
  have a : ContDiff ℝ 1 b := (div_smooth γ k l).pow 2
  have t : ∀ s x, b (hit l s x) = b x := by simp [b,div_hit]
  have p : ∀ x, x ∈ tsupport (fun y => b y * u y) → radius k ≤ ‖rel l x‖ := by
    have z : IsClosed {x | radius k ≤ ‖rel l x‖} := isClosed_le continuous_const (rel_cont l).norm
    refine fun x hx => closure_minimal (s := Function.support (fun y => b y * u y)) ?_ z hx
    intro y hy
    change radius k ≤ ‖rel l y‖
    by_contra! r
    exact hy (by simp [b,divide,small k l r.le])
  have e := single k l w (a.mul d) h.mul_left p
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (e.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))))
  · change derivative γ k l g v x * u x = _
    unfold derivative
    rw [← cancel γ k l x]
    unfold b
    ring
  simp only [tangent_invariant l a t d]
  have z : fullRate γ l x = weight γ l x^2 := (sq_sqrt (full_nn _ _ _)).symm
  rw [density,z,← cancel γ k l x]
  unfold b
  ring

theorem density_int (g : PDF (Config n)) : Integrable (density k l g) :=
  g.int.bdd_mul ((loc_smooth k l).continuous.pow 2).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (unit k l x).1 (unit k l x).2)

theorem derivative_int (γ : ℝ) (v : ScoreSpace g) : Integrable (derivative γ k l g v) := by
  have d := (loc_smooth k l).continuous.mul (div_smooth γ k l).continuous
  obtain ⟨C,c⟩ := ((loc_compact k l).mul_right).exists_bound_of_continuous d
  have h := g.expect_int.mp ((Lp.memLp (v.ofLp l)).integrable (by norm_num))
  exact h.bdd_mul d.aestronglyMeasurable (ae_of_all _ c)

theorem root_eq (g : PDF (Config n)) (x) :
    √(density k l g x) = localize k l x * √(g x) := by
  rw [density,sqrt_mul (sq_nonneg _),sqrt_sq (unit k l x).1]

theorem local_root (lo : -3 ≤ γ) (hi : γ ≤ 1) (w : WeakScore γ g v) :
    WeakAngular l (fun x => localize k l x * √(g x))
      (fun x => localize k l x * direction γ g v l x) := by
  simp_rw [← root_eq]
  refine chain (density_int k l g) (derivative_int k l γ v) (local_weak k l w)
    (fun x => mul_nonneg (sq_nonneg _) (g.nonneg x)) (fun x => ?_)
    (fun x hx => ?_) (fun u d h => ?_)
  · rw [root_eq]
    unfold derivative direction divide
    have z := sq_sqrt (g.nonneg x)
    linear_combination -(localize k l x ^ 2 * inverse γ l x * v.ofLp l x) * z
  · simp only [density,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hx
    rcases hx with hx|hx <;> simp [direction,hx]
  refine (direction_test lo hi v l ((loc_smooth k l).continuous.mul d.continuous)
    h.mul_left).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  ring

end KacLandau.Barrier.Entropy.Root
end

import KacLandau.CorrelationTests
import KacLandau.DualChaos
import KacLandau.Directed

/-!
# Feng–Wang, §2. The signed backward observable

The same family satisfies the backward weak equation with the prescribed
terminal U-statistic, realizes the marginal identity and has the two
vanishing correlation pairings. The two projections in the last part use
the first one and the first two labels.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
open Duality

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
  {k n : ℕ} {φ : Velocity → ℝ} {B : ℝ}

theorem Duality.initial_pairing (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (p : 0 < T) (hn : k ≤ n) (d : Continuous φ) (bp : 0 < B) (b : ∀ v, |φ v| ≤ B)
    {W : ℝ → Test (Config n)} (r : Represents γ T (observable k d bp b n) W) :
    (∫ x, signed k B (W 0) x ∂law n (f 0).prob) =
      ∫ y, ∏ i, φ (y i) ∂((F n T).marginal (f T) k).prob := by
  have s := (sys.master h.lower h.upper p).selected h.lower h.upper
    (h.normal 0 le_rfl) h.one h.initial_cap n T (right_mem_Icc.mpr p.le)
  have q := r 0 _ ((f 0).tensor n).int
  rw [sub_zero, s.dual, observable, dite_eq_left hn, test_expect,
    terminal_expect hn (fun e => (F n T).block (f T) s.symm e.injective) d b,
    prod_eq] at q
  unfold signed
  rw [integral_sub ((W 0).integrable _ |>.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← q,
    mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0), add_sub_cancel_right]

/-- A signed, symmetric solution of the backward equation, with the terminal
data of §2.1 and both weak-star conclusions of §2.2. -/
theorem Article.duality (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ Φ : ∀ n, ℝ → Config n → ℝ,
      (∀ n t, Measurable (Φ n t) ∧ (∀ x, |Φ n t x| ≤ B^k) ∧
        ∀ (σ : Perm n) x, Φ n t (x ∘ σ) = Φ n t x) ∧
      (∀ n, k ≤ n → ∀ ψ : Config n → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ x, ψ x * Φ n T x) = (∫ x, ψ x * terminal k φ x) ∧
        ContinuousOn (fun t => ∫ x, ψ x * Φ n t x) (Iic T) ∧
        ∀ t < T, HasDerivAt (fun s => ∫ x, ψ x * Φ n s x)
          (-(∫ x, landauMaster γ n ψ x * Φ n t x)) t) ∧
      (∀ n, k ≤ n → (∫ x, Φ n 0 x ∂law n (f 0).prob) =
        ∫ y, ∏ i, φ (y i) ∂((F n T).marginal (f T) k).prob) ∧
      WeakStarZero T (fun t => law 1 (f t).prob) (fun n t => correlation 1 (f t).prob (Φ n t)) ∧
      WeakStarZero T (fun t => law 2 (f t).prob)
        (fun (n : ℕ) t x => (n:ℝ) * correlation 2 (f t).prob (Φ n t) x) := by
  obtain ⟨W,r,u,v⟩ := Article.proposition_2_3_weak_star h sys info moment p hk d bp b
  refine ⟨fun n t => signed k B (W n t), ?_, ?_,
    fun n hn => initial_pairing h sys p hn d bp b (r n).2, u, v⟩
  · intro n t
    refine ⟨(measurable_const.mul (W n t).meas).sub measurable_const, fun x => ?_, ?_⟩
    · unfold signed
      rw [abs_le]
      have l := mul_nonneg (pow_pos bp k).le ((W n t).nonneg x)
      have y := mul_le_of_le_one_right (pow_pos bp k).le ((W n t).le_one x)
      constructor <;> linarith
    intro σ x
    unfold signed
    simp only [(r n).1 t]
  intro n hn ψ hd hc
  have e := (r n).2.signed_weak h.lower h.upper (B^k) ψ hd hc
  refine ⟨e.1.trans ?_,e.2⟩
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (ψ x * ·) (signed_terminal hn d bp b x))

end KacLandau
end

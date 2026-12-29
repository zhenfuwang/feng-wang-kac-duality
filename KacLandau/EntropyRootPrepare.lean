import KacLandau.EntropyRootCore

/-! # Normalized Gaussian regularization for correlated configuration laws -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix.Restart

variable {n : ℕ} {M : ℝ} {P : PDF (Config n)}

def Sandwich (Q : PDF (Config n)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x, c * gaussianLaw n x ≤ Q x ∧ Q x ≤ C * gaussianLaw n x

def cap (n : ℕ) (M : ℝ) := 2 * (2 * M + 1 + Equilibrium.cap ^ n)

theorem cap_ge (n : ℕ) (m : 0 ≤ M) : 1 ≤ cap n M ∧ M ≤ cap n M := by
  unfold cap
  have h := one_le_pow₀ Equilibrium.cap_one (n := n)
  constructor <;> linarith

theorem dominated (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (Q : ℕ → PDF (Config n)) (E : Config n → ℝ), Integrable E ∧
      (∀ k, ContDiff ℝ ∞ (Q k).val ∧ Sandwich (Q k) ∧ ∀ x, Q k x ≤ cap n M) ∧
      ∀ᵐ x, (∀ k, Q k x * scale x ≤ E x) ∧ Tendsto (fun k => Q k x) atTop (𝓝 (P x)) := by
  obtain ⟨u,D,j,h,e⟩ := core ip m b
  let f (k : ℕ) (x) := u k x + shrink k * gaussianLaw n x
  let Z (k : ℕ) := ∫ x, f k x
  let E (x) := D x + gaussianLaw n x * scale x
  have i : Integrable E := j.add (gauss_scale n)
  have d (k) : ContDiff ℝ ∞ (f k) := (h k).1.add (contDiff_const.mul (gauss_smooth n))
  have a (k) : Integrable (f k) :=
    ((h k).1.continuous.integrable_of_hasCompactSupport (h k).2.1).add
      ((gaussianLaw n).int.const_mul _)
  have q (k x) := mul_le_of_le_one_left (gaussianLaw n |>.nonneg x) (shrink_le k)
  have p (k x) : 0 ≤ f k x := add_nonneg ((h k).2.2 x).1
    (mul_nonneg (shrink_pos k).le (gauss_pos x).le)
  have v : ∀ᵐ x, (∀ k, f k x * scale x ≤ E x) ∧
      Tendsto (fun k => f k x) atTop (𝓝 (P x)) := by
    filter_upwards [e] with x hx
    refine ⟨fun k => ?_,?_⟩
    · unfold f E
      rw [add_mul]
      exact add_le_add (hx.1 k) (mul_le_mul_of_nonneg_right (q k x) (scale_pos x).le)
    simpa only [zero_mul,add_zero] using hx.2.add (shrink_lim.mul_const (gaussianLaw n x))
  have y : Tendsto Z atTop (𝓝 1) := by
    rw [← P.mass]
    refine tendsto_integral_of_dominated_convergence _ (fun k => (a k).1)
      i (fun k => ?_) (v.mono fun _ hx => hx.2)
    filter_upwards [v] with x hx
    rw [Real.norm_of_nonneg (p _ _)]
    exact (le_mul_of_one_le_right (p k x) (scale_one _)).trans (hx.1 k)
  obtain ⟨N,r⟩ := eventually_atTop.1 (y.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  have t (k) := r (k+N) (Nat.le_add_left N k)
  have z (k) : 0 < Z (k+N) := by linarith [t k]
  let Q (k : ℕ) : PDF (Config n) := {
    val x := f (k+N) x / Z (k+N)
    meas := (d _).continuous.measurable.div_const _
    nonneg x := div_nonneg (p _ _) (z k).le
    int := (a _).div_const _
    mass := by rw [integral_div]; exact div_self (z k).ne' }
  have m2 (k x) : Q k x ≤ 2 * f (k+N) x := by
    change f (k+N) x / Z (k+N) ≤ _
    rw [div_le_iff₀ (z k)]
    nlinarith [t k,p (k+N) x]
  refine ⟨Q,_,i.const_mul 2,fun k => ⟨(d _).div_const _,?_,fun x => ?_⟩,?_⟩
  · let m := k+N
    have s : HasCompactSupport (fun x => u m x * (gaussianLaw n x)⁻¹) := (h m).2.1.mul_right
    obtain ⟨C,c⟩ := s.exists_bound_of_continuous ((h m).1.continuous.mul
      ((gauss_smooth n).continuous.inv₀ fun x => (gauss_pos x).ne'))
    have y (x) : u m x ≤ C * gaussianLaw n x := by
      apply (div_le_iff₀ (gauss_pos x)).mp
      rw [div_eq_mul_inv]
      exact (le_abs_self _).trans (c x)
    refine ⟨shrink m / Z m,2*(C + shrink m),div_pos (shrink_pos _) (z k),fun x => ⟨?_,?_⟩⟩
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left ((h m).2.2 x).1) (z k).le
    refine (m2 k x).trans ?_
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (y x) le_rfl) zero_le_two
  · exact (m2 k x).trans (mul_le_mul_of_nonneg_left
      (add_le_add ((h _).2.2 x).2 ((q _ _).trans (gauss_cap x))) zero_le_two)
  filter_upwards [v] with x hx
  refine ⟨fun k => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (m2 k x) (scale_pos x).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx.1 _) zero_le_two)
  have l := (hx.2.div y one_ne_zero).comp (tendsto_add_atTop_nat N)
  simpa only [div_one] using! l

end KacLandau.Appendix.Restart
end

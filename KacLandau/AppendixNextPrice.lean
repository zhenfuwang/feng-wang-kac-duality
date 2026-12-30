import KacLandau.AppendixNextLayer
import KacLandau.AppendixNextVolume

/-! # Uniform bound for the angular energy of a single collision layer -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


open Appendix.Restart

variable {r γ : ℝ}

theorem power_le (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {s : ℝ} (p : 0 < r) (q : r ≤ 1) (e : r ≤ s) :
    s ^ γ * s ^ 2 ≤ (1+s^3)/r := by
  have a := p.trans_le e
  rw [← Real.rpow_natCast (n := 2) s,← Real.rpow_add a]
  by_cases b : 1 ≤ s
  · have d := Real.rpow_le_rpow_of_exponent_le b (show γ + (↑(2:ℕ) : ℝ) ≤ 3 by
      norm_num; linarith)
    norm_num at d
    refine d.trans ?_
    exact (le_add_of_nonneg_left zero_le_one).trans (le_div_self (by positivity) p q)
  have d := Real.rpow_le_rpow_of_exponent_ge a (le_of_not_ge b)
    (show (-1:ℝ) ≤ γ + (↑(2:ℕ) : ℝ) by norm_num; linarith)
  rw [Real.rpow_neg_one] at d
  refine (d.trans (one_div_le_one_div_of_le p e |>.trans_eq (one_div _) |>.trans'
    (one_div s).symm.le)).trans ?_
  rw [← one_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p.le

theorem rate_le (lo : -3 ≤ γ) (hi : γ ≤ 1) (k : ℕ)
    (p : 0 < r) (q : r ≤ 1) {x : Config n} (hx : x ∈ tsupport (layer k r)) :
    rate γ l x * ‖rel l x‖ ^ 2 ≤ (1+‖rel l x‖^3)/r := by
  by_cases e : l.1 = l.2.1
  · simp [rel,e]; positivity
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast l.1.pos
  rw [rate,ite_eq_right e,fullRate]
  exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) a) (sq_nonneg _)).trans
    (power_le lo hi p q (layer_support l k p hx e))

theorem shell_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Config n,
      shellCut k x ^ 2 * (1+‖rel l x‖^3) ≤ B * gaussianLaw n x := by
  let f (x : Config n) := shellCut k x ^ 2 * (1+‖rel l x‖^3) / gaussianLaw n x
  have c : Continuous f :=
    ((((shellCut_smooth k).continuous.pow 2).mul
      (continuous_const.add ((rel_cont l).norm.pow 3)))).div (gauss_smooth n).continuous
        fun x => (gauss_pos x).ne'
  have t : HasCompactSupport f := HasCompactSupport.intro (shellCut_support k).isCompact
    fun x hx => by simp [f,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨B,b⟩ := t.exists_bound_of_continuous c
  refine ⟨B,(norm_nonneg _).trans (b 0),fun x => (div_le_iff₀ (gauss_pos x)).mp ?_⟩
  exact (le_abs_self (f x)).trans (by simpa using b x)

def volSum (r : ℝ) (x : Config n) :=
  ∑ j : Label n, gaussianLaw n x * corridor (2*r) j x

theorem volSum_int (r : ℝ) : Integrable (volSum r (n := n)) :=
  integrable_finsetSum _ fun j _ => corridor_int j _

theorem volSum_bound (p : 0 < r) :
    (∫ x : Config n, volSum r x) ≤ (Fintype.card (Label n) : ℝ) * (V * (2*r)^3) := by
  unfold volSum
  rw [integral_finsetSum _ (fun j _ => corridor_int j _)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ (α := Label n))
      (fun j _ => corridor_bound j (show 0 ≤ 2*r by positivity))

theorem layer_price (lo : -3 ≤ γ) (hi : γ ≤ 1) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x,
      price l (layer k r) (rate γ l) x ≤ A/r^3 * volSum r x := by
  obtain ⟨C,c,d⟩ := layer_bound n
  obtain ⟨B,b,e⟩ := shell_bound l k
  refine ⟨C^2*B,by positivity,fun r p q x => ?_⟩
  have u (j : Label n) := mul_nonneg (gauss_pos x).le (corridor_nn j (2*r) x)
  by_cases h : tangent l (layer k r) x = 0
  · rw [price,h,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => u j)
  obtain ⟨hx,j,y,z⟩ := layer_active l k p h
  have v : gaussianLaw n x ≤ volSum r x := by
    have a := Finset.single_le_sum (s := Finset.univ) (fun j _ => u j) (Finset.mem_univ j)
    rwa [corridor_hit j y z,mul_one] at a
  have t := pow_le_pow_left₀ (abs_nonneg _) (d k p l x) 2
  rw [sq_abs] at t
  unfold price
  refine (mul_le_mul_of_nonneg_left t (rate_nn _ _ _)).trans ?_
  calc
    _ = (C/r)^2 * shellCut k x ^ 2 * (rate γ l x * ‖rel l x‖ ^ 2) := by ring
    _ ≤ (C/r)^2 * shellCut k x ^ 2 * ((1+‖rel l x‖^3)/r) :=
      mul_le_mul_of_nonneg_left (rate_le l lo hi k p q hx) (by positivity)
    _ = C^2/r^3 * (shellCut k x ^ 2 * (1+‖rel l x‖^3)) := by ring
    _ ≤ C^2/r^3 * (B * volSum r x) :=
      mul_le_mul_of_nonneg_left ((e x).trans (mul_le_mul_of_nonneg_left v b)) (by positivity)
    _ = _ := by ring

theorem layer_cost (lo : -3 ≤ γ) (hi : γ ≤ 1) (k : ℕ) :
    ∃ D : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∫ x, price l (layer k r) (rate γ l) x) ≤ D := by
  obtain ⟨A,a,b⟩ := layer_price l lo hi k
  refine ⟨A * Fintype.card (Label n) * V * 8,fun r p q => ?_⟩
  have i := patch_int l γ (layer_diff k r) (layer_compact k r) (layer_away n k p)
  refine (integral_mono i ((volSum_int r).const_mul _) (b r p q)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (volSum_bound p) (by positivity)).trans_eq ?_
  field_simp
  ring

end KacLandau.Barrier.Entropy.Root.Uniqueness
end

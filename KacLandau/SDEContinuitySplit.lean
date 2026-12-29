import KacLandau.SDEContinuitySingular

/-! # Uniform truncation estimates for centered fourth powers -/

noncomputable section
open MeasureTheory Set Finset
namespace KacLandau.SDE.Approx

variable {n : ℕ} {γ : ℝ} {φ : Config n → ℝ}

theorem generator_split (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ (C : ℝ) (B : Config n → ℝ), 0 ≤ C ∧ (∀ x, 0 ≤ B x) ∧ Integrable B ∧
      ∀ (x : Config n) {δ : ℝ}, 0 < δ → δ ≤ 1 →
        |generator γ n φ x| ≤ C/δ^4 + δ*B x := by
  choose C c u using fun l => angular_split lo hi l d k
  let B (l : Label n) (x : Config n) := C l * sharp l.1 l.2.1 x
  have i (l) : Integrable (B l) := (sharp_int _ _).const_mul _
  refine ⟨∑ l, C l,fun x => ∑ l, B l x,sum_nonneg fun l _ => c l,
    fun x => sum_nonneg fun l _ => mul_nonneg (c l) (sharp_nn _ _ _),
    integrable_finsetSum _ (fun l _ => i l),fun x δ e a => ?_⟩
  rw [generator_eq_master,← master_eq γ d,master,sum_div,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast l.1.pos
  exact (div_le_self (abs_nonneg _) p).trans (u l x e a)

theorem quartic_split (lo : -3 ≤ γ) (hi : γ ≤ 1) (v : Test (Config n))
    (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val) :
    ∃ (C : ℝ) (B : Config n → ℝ), 0 ≤ C ∧ Integrable B ∧
      ∀ (x : Config n) (y : Config n) {δ : ℝ}, 0 < δ → δ ≤ 1 →
        |quartic γ v.val x (v y)| ≤ δ * B x + ((v x - v y)^2 * C) / δ^4 := by
  obtain ⟨C,B,c,b,i,u⟩ := generator_split lo hi d k
  have k2 : HasCompactSupport (fun x => v x^2) := by simp_rw [sq]; exact k.mul_right
  obtain ⟨D,A,g,z,j,w⟩ := generator_split lo hi (d.pow 2) k2
  refine ⟨6*D+12*C,fun x => 6*A x + 12*B x,by positivity,
    (j.const_mul _).add (i.const_mul _),fun x y δ e a => ?_⟩
  have r : |8*v x + 4*v y| ≤ 12 := by
    rw [abs_le]
    constructor <;> linarith [v.nonneg x,v.nonneg y,v.le_one x,v.le_one y]
  have q : (v x - v y)^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one,abs_le]
    constructor <;> linarith [v.nonneg x,v.nonneg y,v.le_one x,v.le_one y]
  rw [quartic,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (c := 6*(D/δ^4+δ*A x)+12*(C/δ^4+δ*B x)) ?_) (sq_nonneg _)).trans ?_
  · rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_left (w x e a) (by norm_num))
      (mul_le_mul r (u x e a) (abs_nonneg _) (by norm_num))
  · have t : 0 ≤ δ*(6*A x + 12*B x) :=
      mul_nonneg e.le (add_nonneg (mul_nonneg (by norm_num) (z x))
        (mul_nonneg (by norm_num) (b x)))
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_of_le_one_left t q) le_rfl)
    ring

end KacLandau.SDE.Approx
end

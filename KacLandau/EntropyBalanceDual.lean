import KacLandau.EntropyBalanceField

/-! # Sharpness of the variational entropy production for smooth densities -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ : ℝ} {χ : ℝ → ℝ} {g : PDF (Config n)}

def payoff (γ : ℝ) (l : Label n) (f g : Config n → ℝ) (x : Config n) :=
  fullRate γ l x * (2 * f x * tangent l g x - (f x)^2 * g x)

theorem Field.payoff_eq (u : Field n k) (γ : ℝ) (a : SmoothPositive g) (c : Cut χ) :
    (∫ x, u.cost γ x ∂g.prob) = ∑ l, ∫ x, payoff γ l (u.val l) g.val x := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  have i (l : Label n) : Integrable (fun x => potential l (fullRate γ l) (u.val l) x * g x) := by
    rw [u.agree γ c.toTruncation hm l]
    exact ((potential_cont l (rate_cont γ (radius_pos m) c.cont c.near l)
      (u.smooth l)).mul a.smooth.continuous).integrable_of_hasCompactSupport
        (potential_compact l (u.compact l)).mul_right
  rw [g.expect]
  simp only [cost,mul_comm (g.val _),sum_mul]
  rw [integral_finsetSum _ (fun l _ => i l)]
  refine sum_congr rfl fun l _ => ?_
  let w := rate γ (radius m) χ l
  let f := u.val l
  have d : ContDiff ℝ 1 f := u.smooth l
  have e := a.smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have h : Continuous w := rate_cont γ (radius_pos m) c.cont c.near l
  have b : HasCompactSupport f := u.compact l
  have p : Integrable (fun x => w x * tangent l f x * g x) :=
    ((h.mul (tangent_cont l d)).mul e.continuous).integrable_of_hasCompactSupport
      (tangent_compact l b).mul_left.mul_right
  have q : Integrable (fun x => w x * f x * tangent l g.val x) :=
    ((h.mul d.continuous).mul (tangent_cont l e)).integrable_of_hasCompactSupport
      b.mul_left.mul_right
  have k2 : HasCompactSupport (fun x => f x ^ 2) := b.comp_left (g := fun x : ℝ => x^2) (by simp)
  have j : Integrable (fun x => w x * f x ^ 2 * g x) :=
    ((h.mul (d.continuous.pow 2)).mul e.continuous).integrable_of_hasCompactSupport
      k2.mul_left.mul_right
  have r (x) : potential l w f x * g x =
      -2 * (w x * tangent l f x * g x) - w x * f x ^ 2 * g x := by unfold potential; ring
  rw [u.agree γ c.toTruncation hm l]
  change (∫ x, potential l w f x * g x) = _
  simp_rw [r]
  rw [integral_sub (p.const_mul _) j,integral_const_mul,
    angular_ibp l h (fun s x => by simp [w,rate]) d b e,neg_mul_neg,
    ← integral_const_mul,← integral_sub (q.const_mul _) j]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport (u.val l)
  · have z := (le_div_iff₀ (radius_pos m)).mpr
      (show 2 * radius m ≤ ‖rel l x‖ by linarith [u.away l x hx])
    simp only [payoff,w,rate,c.far _ z,fullRate,f]
    ring
  simp [payoff,f,image_eq_zero_of_notMem_tsupport hx]

theorem recovery_payoff (γ : ℝ) (a : SmoothPositive g) (l : Label n) (k : ℕ) (x : Config n) :
    payoff γ l ((recovery a k).val l) g.val x =
      (2 * mask k l x - (mask k l x)^2) * square l (fullRate γ l) g.val x := by
  have h := a.pos x
  simp only [payoff,recovery,square]
  field_simp

theorem mask_factor (k : ℕ) (l : Label n) (x : Config n) :
    2 * mask k l x - (mask k l x)^2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨p,q⟩ := mask_unit k l x
  exact ⟨by nlinarith,by nlinarith [sq_nonneg (1-mask k l x)]⟩

theorem recovery_limit (a : SmoothLaw γ g) (c : Cut χ) :
    Tendsto (fun k => ∫ x, (recovery a.toSmoothPositive k).cost γ x ∂g.prob) atTop (𝓝 (fisher γ g)) := by
  simp_rw [fun k => (recovery a.toSmoothPositive k).payoff_eq γ a.toSmoothPositive c]
  refine tendsto_finsetSum _ fun l _ => ?_
  simp_rw [recovery_payoff]
  let D := square l (fullRate γ l) g.val
  refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖) (fun k => ?_)
    (a.finite l).norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have q := (mask_smooth k l).continuous
    exact (((q.const_mul 2).sub (q.pow 2)).aestronglyMeasurable).mul (a.finite l).1
  · rw [norm_mul,Real.norm_of_nonneg (mask_factor k l x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (mask_factor k l x).2
  by_cases p : 0 < ‖rel l x‖
  · have v := mask_lim l p
    simpa only [show (2:ℝ)*1-1^2 = 1 by norm_num,one_mul,D] using
      ((v.const_mul 2).sub (v.pow 2)).mul_const (D x)
  have z := norm_le_zero_iff.mp ((firstV_norm l x).trans (le_of_not_gt p))
  simp [square,tangent,z]

end KacLandau.Barrier.Entropy
end

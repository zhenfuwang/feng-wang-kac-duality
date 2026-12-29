import KacLandau.SDEContinuitySquare

/-! # Cancellation in the generator of a fourth power -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.SDE.Approx

variable {n : ℕ} {f : Config n → ℝ}

theorem angular_power (l : Label n) (x : Config n) (d : ContDiff ℝ 2 f) (k : ℕ) :
    angular l (fun y => f y ^ k) x =
      k * ((k-1:ℕ) * f x ^ (k-1-1) * tangent l f x) * tangent l f x +
        k * f x ^ (k-1) * angular l f x := by
  let u := orbit l f x
  let v := orbit l (tangent l f) x
  have z := chain_twice l f x d
  have a : deriv (orbit l (fun y => f y ^ k) x) =
      fun s => k * u s ^ (k-1) * v s :=
    funext fun s => ((z.first s).pow k).deriv
  have b := ((((z.first 0).pow (k-1)).const_mul (k:ℝ)).mul (z.second 0)).deriv
  rw [angular,a,angular_eq l f x d]
  simpa only [u,v,Pi.pow_apply,orbit,hit,collide_zero] using! b

theorem quartic_generator (γ : ℝ) (x : Config n) (d : ContDiff ℝ 2 f) (y : ℝ) :
    generator γ n (fun z => f z^4) x -
      4 * (generator γ n (fun z => f z^3) x * y^1) +
      6 * (generator γ n (fun z => f z^2) x * y^2) -
      4 * (generator γ n (fun z => f z^1) x * y^3) =
    (f x - y)^2 * (6 * generator γ n (fun z => f z^2) x -
      (8*f x + 4*y) * generator γ n f x) := by
  have e (k : ℕ) : generator γ n (fun z => f z ^ k) x =
      master γ n (fun z => f z^k) x := by
    rw [generator_eq_master,master_eq γ (d.pow k)]
  rw [e,e,e,e,generator_eq_master γ f,← master_eq γ d]
  simp only [master,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [angular_power l x d]
  norm_num
  ring

end KacLandau.SDE.Approx
end

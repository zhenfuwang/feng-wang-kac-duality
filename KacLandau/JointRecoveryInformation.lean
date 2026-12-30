import KacLandau.JointRecoveryMixture

/-! # Strong recovery of the initial law with upper control of its information -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open Entropy.Root
open Appendix.Restart (gaussianLaw gauss_cap gauss_pos gauss_smooth)
variable {C : ℝ} {R : PDF (Config n)}


theorem distance_bound (R : PDF (Config n)) (m : ℕ) :
    lOne ((approxLaw R m).val - R.val) ≤
      lOne (spread m R - R.val) + radius m + missing R m := by
  have a := ((spread_int m R).sub R.int).abs
  have b := (spread_int m R).const_mul (radius m)
  have c := (gaussianLaw n).int.const_mul (missing R m)
  refine (integral_mono ((approxLaw R m).int.sub R.int).abs ((a.add b).add c)
    (fun x => ?_)).trans ?_
  · simp only [Pi.sub_apply,Pi.add_apply,approxLaw]
    have u := mul_nonneg (radius_pos m).le (spread_nn m R x)
    have v := mul_nonneg (missing_range R m).1.le (gauss_pos x).le
    rw [abs_le]
    constructor <;> linarith [le_abs_self (spread m R x - R x),neg_le_abs (spread m R x - R x)]
  rw [integral_add' (a.add b) c,integral_add' a b,integral_const_mul,integral_const_mul,
    (gaussianLaw n).mass,mul_one]
  exact add_le_add_left (add_le_add_right
    (mul_le_of_le_one_right (radius_pos m).le (spread_area R m).2) _) _

theorem law_distance (R : PDF (Config n)) :
    Tendsto (fun m => lOne ((approxLaw R m).val - R.val)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => lOne_nn _) (distance_bound R)
    (by simpa only [zero_add] using ((spread_distance R).add radius_lim).add (missing_limit R))

theorem law_tests (R : PDF (Config n)) : WeakTests (approxLaw R) atTop R :=
  Appendix.weak_of_lOne (law_distance R)

theorem gaussian_fisher (n : ℕ) : (gaussianLaw n).jointFisher ≠ ⊤ := by
  obtain ⟨p,h⟩ := Equilibrium.fisher 0
  rw [gaussianLaw,h.tensor_jointFisher n]
  exact ENNReal.ofReal_ne_top

def ceiling (R : PDF (Config n)) (C : ℝ) (m : ℕ) :=
  (1-radius m)*((1+radius m)*R.jointFisher.toReal + 8*radius m*C^2) +
    missing R m*(gaussianLaw n).jointFisher.toReal

theorem fisher_bound (h : R.jointFisher ≠ ⊤) (d : GradientBound n C) (m : ℕ) :
    (approxLaw R m).jointFisher ≤ ENNReal.ofReal (ceiling R C m) := by
  refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨A,b⟩ := (integrand_support v).exists_bound_of_continuous (integrand_cont v)
  have a (u : Config n → ℝ) (i : Integrable u) :
      Integrable (fun x => u x * integrand v x) :=
    i.mul_bdd (integrand_cont _).aestronglyMeasurable (ae_of_all _ b)
  have y := JointFisher.le v (gaussian_fisher n)
  rw [PDF.expect] at y
  rw [PDF.expect]
  simp only [approxLaw,add_mul,mul_assoc]
  rw [integral_add ((a _ (spread_int m R)).const_mul _) ((a _ (gaussianLaw n).int).const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (spread_fisher h m d v) (remaining m).1)
    (mul_le_mul_of_nonneg_left y (missing_range R m).1.le)

theorem ceiling_limit (R : PDF (Config n)) (C : ℝ) :
    Tendsto (ceiling R C) atTop (𝓝 R.jointFisher.toReal) := by
  unfold ceiling
  simpa only [sub_zero,add_zero,one_mul,mul_zero,zero_mul] using
    ((radius_lim.const_sub 1).mul (((radius_lim.const_add 1).mul_const R.jointFisher.toReal).add
      ((radius_lim.const_mul 8).mul_const (C^2)))).add
      ((missing_limit R).mul_const (gaussianLaw n).jointFisher.toReal)

theorem upper_approximation (R : PDF (Config n)) (D : ENNReal) (a : R.jointFisher < D) :
    ∀ᶠ m in atTop, (approxLaw R m).jointFisher ≤ D := by
  have h := a.ne_top
  obtain ⟨C,d⟩ := gradient_bound n
  have l := (ENNReal.continuous_ofReal.tendsto _).comp (ceiling_limit R C)
  rw [ENNReal.ofReal_toReal h] at l
  filter_upwards [l.eventually (gt_mem_nhds a)] with m b
  exact (fisher_bound h d m).trans b.le

end KacLandau.JointFisher.Recovery
end

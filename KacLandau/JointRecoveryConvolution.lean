import KacLandau.JointRecoveryCore

/-! # Upper control of joint Fisher information after radial convolution -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


open Entropy.Root
open scoped Convolution
variable {C : ℝ} {R : PDF (Config n)}

def moved (v : Field n) (z : Config n) : Field n where
  val x := v.val (x+z)
  smooth := v.smooth.comp (contDiff_id.add contDiff_const)
  support := v.support.comp_homeomorph (Homeomorph.addRight z)

theorem moved_eq (v : Field n) (z x : Config n) :
    integrand (moved v z) x = integrand v (x+z) := by
  have d : HasFDerivAt (fun x : Config n => x + z) (ContinuousLinearMap.id ℝ (Config n)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const z
  have e := ((v.smooth.differentiable (by decide) (x+z)).hasFDerivAt.comp x d).fderiv
  simp only [integrand,div,moved]
  change 2 * LinearMap.trace ℝ (Config n)
    (fderiv ℝ (v.val ∘ fun x => x+z) x).toLinearMap - _ = _
  rw [e]
  rfl

theorem core_bound (h : R.jointFisher ≠ ⊤) (m : ℕ) (d : GradientBound n C)
    (v : Field n) :
    (∫ x, core m R x * integrand v x) ≤ (1+radius m)*R.jointFisher.toReal + 8*radius m*C^2 := by
  have a : (∫ x, core m R x * integrand v x) =
      ∫ x, Barrier.cutoff m x ^ 2 * integrand v x ∂R.prob := by
    rw [PDF.expect]
    exact integral_congr_ae (ae_of_all _ fun x => by unfold core; ring)
  have i : Integrable (fun x => Barrier.cutoff m x ^ 2 * integrand v x) R.prob :=
    (((cutoff_smooth m).continuous.pow 2).mul (integrand_cont v)).integrable_of_hasCompactSupport
      (integrand_support v).mul_left
  have j : Integrable (integrand (cutField m v)) R.prob :=
    (integrand_cont _).integrable_of_hasCompactSupport (integrand_support _)
  rw [a]
  refine (integral_mono i ((j.const_mul (1+radius m)).add (integrable_const (8*radius m*C^2)))
    (pointwise m d v)).trans ?_
  rw [integral_add' (j.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (JointFisher.le _ h)
    (add_nonneg zero_le_one (radius_pos m).le)) _

theorem spread_fisher (h : R.jointFisher ≠ ⊤) (m : ℕ) (d : GradientBound n C)
    (v : Field n) :
    (∫ x, spread m R x * integrand v x) ≤ (1+radius m)*R.jointFisher.toReal + 8*radius m*C^2 := by
  let J (x y : Config n) := kernel m y * core m R (x-y) * integrand v x
  have q : Integrable (Function.uncurry J) (volume.prod volume) := by
    obtain ⟨A,b⟩ := (integrand_support v).exists_bound_of_continuous (integrand_cont v)
    exact ((kernel_int m).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (core_int m R)).mul_bdd
      ((integrand_cont v).comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => b z.1)
  have e (x) : spread m R x * integrand v x = ∫ y, J x y := by
    have : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
      (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
      (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩
    rw [spread,mollify,convolution_mul_swap,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by unfold J; ring)
  let B := (1+radius m)*R.jointFisher.toReal + 8*radius m*C^2
  simp_rw [e]
  rw [integral_integral_swap q]
  refine (integral_mono q.integral_prod_right ((kernel_int m).mul_const B) (fun y => ?_)).trans_eq ?_
  · change (∫ x, J x y) ≤ kernel m y * B
    rw [← integral_add_right_eq_self (fun x => J x y) y]
    simp only [J,add_sub_cancel_right,mul_assoc,integral_const_mul]
    have u := core_bound h m d (moved v y)
    simp only [moved_eq] at u
    exact mul_le_mul_of_nonneg_left u (kernel_nn _ _)
  rw [integral_mul_const,kernel_one,one_mul]

end KacLandau.JointFisher.Recovery
end

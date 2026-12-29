import KacLandau.EntropyBalance
import KacLandau.AppendixInitialDensity

/-!
# Gaussian comparison for the regularized master equation

The centered tensor Gaussian solves the full equation when its variance
grows at rate twice the viscosity, since every collision preserves energy.
Thus Gaussian upper and lower bounds at time zero propagate on the whole
strip. In particular the logarithmic chain rule applies at every point.
-/

noncomputable section
open Set Filter MeasureTheory Finset Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ}

def gaussian (C d : ℝ) (x : Config n) :=
  C * exp (-(3 * n / 2) * log d - energy x / (2 * d))

theorem gaussian_smooth (C d : ℝ) : ContDiff ℝ 2 (gaussian C d : Config n → ℝ) :=
  contDiff_const.mul (contDiff_const.sub
    ((energy_smooth.of_le (by norm_cast)).div_const _)).exp

private theorem gaussian_line (C A E X d : ℝ) :
    deriv (deriv (fun s : ℝ => C * exp (A - (E + (2 * s * X + s ^ 2)) / (2 * d)))) 0 =
      C * exp (A - E / (2 * d)) * (X^2 / d^2 - 1 / d) := by
  let g (s : ℝ) := C * exp (A - (E + (2 * s * X + s ^ 2)) / (2 * d))
  let v (s : ℝ) := -((X + s) / d)
  have p (s : ℝ) : HasDerivAt g (g s * v s) s := by
    have k := hasDerivAt_id' s
    have h := ((((k.const_mul 2).mul_const X).add (k.pow 2)).const_add E).div_const (2*d)
    convert! ((h.const_sub A).exp.const_mul C) using 1
    simp only [g,v,Pi.add_apply,Pi.pow_apply]
    push_cast
    ring
  have q : HasDerivAt v (-(1/d)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add X).div_const d).neg
  change deriv (deriv g) 0 = _
  rw [show deriv g = g * v from funext fun s => (p s).deriv,((p 0).mul q).deriv]
  simp only [g,v,mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    add_zero]
  ring

theorem gaussian_laplacian (C d : ℝ) (x : Config n) :
    laplacian (gaussian C d) x =
      gaussian C d x * (energy x / d^2 - 3 * n / d) := by
  have k (i : Fin n) (a : Axis) :
      fderiv ℝ (fderiv ℝ (gaussian C d)) x (Pi.single i (basis a)) (Pi.single i (basis a)) =
        gaussian C d x * ((x i a)^2 / d^2 - 1 / d) := by
    rw [← (line_second (gaussian_smooth C d) x (Pi.single i (basis a))).1]
    simp only [gaussian,shift_energy]
    exact gaussian_line _ _ _ _ _
  simp only [laplacian,k,← mul_sum,sum_sub_distrib,← sum_div,energy,KacLandau.total,
    kinetic,EuclideanSpace.real_norm_sq_eq]
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem gaussian_generator (γ ε C d : ℝ) (χ : ℝ → ℝ) (x : Config n) :
    regularized γ ε χ n (gaussian C d) x =
      ε * (gaussian C d x * (energy x / d^2 - 3 * n / d)) := by
  have k (l : Label n) : orbit l (gaussian C d) x = fun _ => gaussian C d x :=
    funext fun s => by simp only [orbit,gaussian,scale_hit_energy]
  rw [regularized_angular _ _ _ (gaussian_smooth C d),gaussian_laplacian]
  simp only [angular,k,deriv_const',mul_zero,zero_div,sum_const_zero,zero_add]

theorem gaussian_solution (γ C T : ℝ) (χ : ℝ → ℝ) (hε : 0 ≤ ε) :
    ClassicalSolution γ ε χ T (fun s => (gaussian C (1 + 2*ε*s) : Config n → ℝ)) := by
  have h (s : ℝ) (hs : 0 ≤ s) : 1 ≤ 1 + 2*ε*s := le_add_of_nonneg_right (by positivity)
  have p (s : ℝ) (hs : 0 ≤ s) := zero_lt_one.trans_le (h s hs)
  refine ⟨?_,⟨|C|,fun s hs x => ?_⟩,fun _ _ => gaussian_smooth _ _,?_⟩
  · have c : ContinuousOn (fun z : ℝ × Config n => 1 + 2*ε*z.1) (Icc 0 T ×ˢ univ) := by fun_prop
    exact (Real.continuous_exp.comp_continuousOn (((c.log (fun z hz => (p z.1 hz.1.1).ne')).const_mul (-(3*n/2 : ℝ))).sub
      ((energy_cont.comp continuous_snd).continuousOn.div₀ (c.const_mul 2)
        (fun z hz => (mul_pos (by norm_num) (p z.1 hz.1.1)).ne')))).const_mul _
  · rw [gaussian,abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr ?_)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (log_nonneg (h _ hs.1))).trans
      (div_nonneg (energy_nn x) (mul_nonneg (by norm_num) (p s hs.1).le)))
  intro s hs x
  rw [gaussian_generator]
  have b : HasDerivAt (fun u : ℝ => 1 + 2*ε*u) (2*ε) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2*ε)).const_add 1
  have z := p s hs.1.le
  have w := (hasDerivAt_const s (energy x)).div (b.const_mul 2)
    (mul_pos (by norm_num) z).ne'
  convert! ((((b.log z.ne').const_mul (-(3*n/2 : ℝ))).sub w).exp.const_mul C) using 1
  simp only [gaussian,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

end KacLandau.Barrier.Entropy
end

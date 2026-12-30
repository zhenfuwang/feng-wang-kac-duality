import KacLandau.ParabolicInvariant
import KacLandau.ParabolicTight

/-!
# Integrable bounds on Gaussian second differences

The heat kernel itself is not compactly supported. We absorb the polynomial
growth of two derivatives into a Gaussian with twice the variance and absorb
the bounded translation by doubling the variance once more.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
open Heat

variable {n : ℕ} {d t ε γ T M : ℝ} {χ : ℝ → ℝ}

theorem tail_int (n : ℕ) (p : 0 < d) :
    Integrable (fun x : Config n => exp (-(energy x / d))) := by
  simpa only [energy,div_eq_inv_mul] using
    (PDF.tensor_exp (gaussian_int d⁻¹ (by positivity)) le_rfl n).1

theorem kernel_int (n : ℕ) (p : 0 < d) : Integrable (K d : Config n → ℝ) := by
  simp_rw [show (K d : Config n → ℝ) =
    (fun x => peak n d * exp (-(energy x / (2*d)))) from funext (K_form d)]
  exact (tail_int n (by positivity : 0 < 2*d)).const_mul _

theorem shift_bound (x u : Config n) {s : ℝ} (h : |s| ≤ 1) :
    energy x ≤ 2 * energy (x + s • u) + 2 * energy u := by
  have z : energy x ≤ 2 * energy (x + s • u) + 2 * energy (s • u) := by
    simp only [energy,KacLandau.total,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [kinetic,Pi.add_apply]
    have y := norm_sub_le (x j + (s • u) j) ((s • u) j)
    rw [add_sub_cancel_right] at y
    nlinarith [sq_nonneg (‖x j + (s • u) j‖ - ‖(s • u) j‖),
      pow_le_pow_left₀ (norm_nonneg _) y 2]
  rw [energy_smul] at z
  have q : s ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith [mul_le_of_le_one_left (energy_nn u) q]

theorem gaussian_hessian (p : 0 < d) (x : Config n) :
    ‖fderiv ℝ (fderiv ℝ (K d)) x‖ ≤
      peak n d * (‖Heat.slope n d‖ + 4*d*‖Heat.slope n d‖ ^ 2) *
        exp (-(energy x / (4*d))) := by
  let L := Heat.slope n d
  let z := energy x / (4*d)
  have w : 0 ≤ z := div_nonneg (energy_nn x) (by positivity)
  have e : ‖K d x‖ = peak n d * exp (-z) * exp (-z) := by
    rw [Real.norm_of_nonneg (K_pos _ _).le,K_form,mul_assoc,← exp_add]
    unfold z
    ring_nf
  have b : ‖x‖^2 * exp (-z) ≤ 4*d := by
    have q := (mul_exp_neg_le_exp_neg_one z).trans (exp_le_one_iff.mpr (by norm_num))
    apply (mul_le_mul_of_nonneg_right (norm_sq_le_energy x) (exp_pos (-z)).le).trans
    unfold z at q
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at q
    exact q
  rw [K_second]
  refine (norm_add_le (K d x • L) ((K d x • L x).smulRight (L x))).trans ?_
  refine (add_le_add_left (ContinuousLinearMap.opNorm_smul_le (K d x) L) _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,mul_assoc ‖K d x‖ ‖L x‖,← sq]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2) (norm_nonneg _))).trans ?_
  rw [e]
  have a := peak_pos n d
  calc
    _ = peak n d * (‖L‖ * exp (-z) + (‖x‖^2 * exp (-z)) * ‖L‖ ^ 2) * exp (-z) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_right (norm_nonneg L)
          (exp_le_one_iff.mpr (neg_nonpos.mpr w))) (mul_le_mul_of_nonneg_right b (sq_nonneg _)))
        a.le) (exp_pos _).le


theorem kernel_dom (n : ℕ) (p : 0 < d) : HeatEnvelope (K d : Config n → ℝ) := by
  intro u
  let A := peak n d * (‖Heat.slope n d‖ + 4*d*‖Heat.slope n d‖ ^ 2)
  have a : 0 ≤ A := by have := peak_pos n d; unfold A; positivity
  refine ⟨_, (tail_int n (show 0 < 8*d by positivity)).const_mul
    (A * ‖u‖^2 * exp (energy u / (4*d))), fun x m => ?_⟩
  obtain ⟨s,hs,e⟩ := line_sample (K_smooth d) x u m
  let y := x + s • u
  let H := fderiv ℝ (fderiv ℝ (K d)) y
  have h := shift_bound x u (hs.le.trans (radius_sizes.range m).2)
  have g : exp (-(energy y / (4*d))) ≤ exp (energy u / (4*d)) * exp (-(energy x / (8*d))) := by
    rw [← exp_add,exp_le_exp]
    unfold y
    field_simp
    linarith
  rw [e,← norm_eq_abs]
  calc
    _ ≤ ‖H‖ * ‖u‖ * ‖u‖ :=
      ((H u).le_opNorm u).trans (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg _))
    _ ≤ A * (exp (energy u / (4*d)) * exp (-(energy x / (8*d)))) * ‖u‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((gaussian_hessian p y).trans (mul_le_mul_of_nonneg_left g a))
          (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem kernel_domain (γ : ℝ) (n : ℕ) (p : 0 < d) : Domain γ (K d : Config n → ℝ) := by
  refine ⟨kernel_int n p,fun l => ⟨fun _ => 0,integrable_zero _ _ _,fun x => ?_⟩⟩
  have a : orbit l (K d) x = fun _ => K d x :=
    funext fun _ => by simp only [orbit,K_form,scale_hit_energy]
  rw [a]
  exact ⟨fun _ => 0,fun _ => 0,
    ⟨fun s => hasDerivAt_const s _,fun s => hasDerivAt_const s _,continuousAt_const⟩,by simp⟩

theorem kernel_valid_profile (γ : ℝ) (p : 0 < ε) (cut : Profile χ) (n : ℕ)
    (b : 0 < d) : (walk_profile γ p cut n).Valid (K d) (fun x => ε * laplacian (K d) x) := by
  have z := valid γ p cut (K_smooth d) (kernel_dom n b) (kernel_domain γ n b)
  have y : regularized γ ε χ n (K d) = fun x => ε * laplacian (K d) x := by
    ext x
    rw [K_lap]
    exact Entropy.gaussian_generator _ _ _ _ _ _
  rwa [y] at z

theorem kernel_valid (γ : ℝ) (p : 0 < ε) (cut : Truncation χ) (n : ℕ)
    (b : 0 < d) : (walk γ p cut n).Valid (K d) (fun x => ε * laplacian (K d) x) :=
  kernel_valid_profile γ p (cut : Profile χ) n b

end KacLandau.Barrier.ViscousWalk
end

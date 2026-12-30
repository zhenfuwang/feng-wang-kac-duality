import KacLandau.EntropyBalanceInitial
import KacLandau.AppendixInitialLimit

/-! # The Euclidean heat kernel on configuration space -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}


def law (n : ℕ) := Equilibrium.law.tensor n

def C (n : ℕ) := ((1:ℝ) * Equilibrium.mass⁻¹ * exp (-(1/2)))^n

def K (d : ℝ) : Config n → ℝ := gaussian (C n) d

def heat (d : ℝ) (f : Config n → ℝ) (x : Config n) :=
  ∫ y, f (x - √d • y) ∂(law n).prob

theorem law_eq (x : Config n) : law n x = K 1 x := by
  simpa only [law,PDF.tensor_apply,one_mul,C,K] using product_gaussian 1 x

theorem amplitude : 0 < C n := by
  have := Equilibrium.mass_pos
  unfold C
  positivity

theorem K_pos (d : ℝ) (x : Config n) : 0 < K d x :=
  mul_pos amplitude (exp_pos _)

theorem K_smooth (d : ℝ) : ContDiff ℝ 2 (K d : Config n → ℝ) :=
  gaussian_smooth _ _

theorem K_lap (d : ℝ) (x : Config n) :
    laplacian (K d) x = K d x * (energy x / d^2 - 3*n/d) :=
  gaussian_laplacian _ d x

theorem energy_smul (a : ℝ) (x : Config n) : energy (a • x) = a^2 * energy x := by
  simp [energy,KacLandau.total,kinetic,norm_smul,mul_pow,Finset.mul_sum]

theorem rank_cfg (n : ℕ) : Module.finrank ℝ (Config n) = 3*n := by
  simp [Config,Module.finrank_pi_fintype,Velocity,Axis,Nat.mul_comm]

theorem K_scale (p : 0 < d) (x : Config n) :
    (√d)^(3*n) * K d (√d • x) = law n x := by
  have v : (√d)^(3*n) = exp ((3*n/2:ℝ) * log d) := by
    rw [← exp_log (pow_pos (sqrt_pos.mpr p) (3*n)),log_pow,log_sqrt p.le]
    push_cast
    ring_nf
  rw [v,law_eq,K,K,gaussian,gaussian,energy_smul,sq_sqrt p.le]
  rw [mul_left_comm,← exp_add,log_one]
  congr 2
  field_simp
  ring

local instance : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
  (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
  (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩

theorem convolution (p : 0 < d) (f : Config n → ℝ) (x : Config n) :
    heat d f x = ∫ y, f y * K d (x-y) := by
  rw [← integral_sub_left_eq_self (fun y => f y * K d (x-y)) volume x]
  simp only [sub_sub_cancel]
  let h (z : Config n) := f (x-z) * K d z
  have w := Measure.integral_comp_smul volume h (√d)
  rw [rank_cfg,smul_eq_mul,abs_of_pos (by positivity : 0 < ((√d)^(3*n))⁻¹)] at w
  have b := congrArg ((√d)^(3*n) * ·) w
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),← integral_const_mul,one_mul] at b
  rw [heat,PDF.expect]
  refine Eq.trans ?_ b
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp [h]; rw [← K_scale p]; ring)

theorem heat_zero (f : Config n → ℝ) (x : Config n) : heat 0 f x = f x := by
  simp [heat]

theorem heat_bound (h : ∀ x, |f x| ≤ M) (d : ℝ) (x : Config n) : |heat d f x| ≤ M := by
  rw [heat,← norm_eq_abs]
  simpa using norm_integral_le_of_norm_le (f := fun y => f (x - √d • y))
    (integrable_const M (μ := (law n).prob))
    (ae_of_all _ fun y => by simpa using h (x - √d • y))

theorem heat_cont (c : Continuous f) (h : ∀ x, |f x| ≤ M) :
    Continuous (fun q : ℝ × Config n => heat q.1 f q.2) := by
  refine continuous_of_dominated (fun q => (show Continuous (fun y => f (q.2 - √q.1 • y))
    from by fun_prop).aestronglyMeasurable) (fun q => ae_of_all _ fun y => ?_)
    (integrable_const M) (ae_of_all _ fun y => ?_)
  · simpa using h (q.2 - √q.1 • y)
  fun_prop

end KacLandau.Barrier.Heat
end

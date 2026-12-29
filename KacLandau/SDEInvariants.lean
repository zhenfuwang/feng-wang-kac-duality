import KacLandau.SDEMaster

/-!
# Noise and drift of collision invariants

The columns of the symmetric square root are linear combinations of the
angular vector fields. A smooth quantity unchanged by the rotations has
both vanishing first stochastic derivative and vanishing Itô drift.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace KacLandau.SDE

variable {n : ℕ}

theorem column_spin (γ : ℝ) (z : Velocity) (a : Axis) :
    column γ z a = (√(‖z‖ ^ γ) / ‖z‖) • ∑ j, z j • spin j a z := by
  have e : (∑ j, z j • spin j a z) = kinetic z • basis a - z a • z := by
    simp only [spin,smul_sub,sum_sub_distrib]
    have h (j) : z j • (z j • basis a) = (z j)^2 • basis a := by rw [sq,mul_smul]
    simp_rw [h,smul_comm (z _) (z a)]
    rw [← sum_smul,← Finset.smul_sum,basis_sum,kinetic,EuclideanSpace.real_norm_sq_eq]
  rw [e]
  apply PiLp.ext
  intro i
  change sigma γ z i a = _
  simp [sigma,transverse,mul_ite,mul_comm (z a)]

def Invariant (φ : Config n → ℝ) : Prop := ∀ l s x, φ (hit l s x) = φ x

variable {φ : Config n → ℝ}

theorem Invariant.mul {ψ : Config n → ℝ} (a : Invariant φ) (b : Invariant ψ) :
    Invariant (φ * ψ) := by
  intro l s x
  simp only [Pi.mul_apply,a _ _ _,b _ _ _]

theorem Invariant.generator_zero (a : Invariant φ) (d : ContDiff ℝ 2 φ)
    (γ : ℝ) (x : Config n) : generator γ n φ x = 0 := by
  have o (l : Label n) : orbit l φ x = fun _ => φ x := funext fun s => a l s x
  rw [generator_eq_master,← master_eq γ d]
  simp [master,angular,o]

theorem Invariant.integrand_zero (a : Invariant φ) (d : ContDiff ℝ 2 φ)
    (γ : ℝ) (c : Channel n) (x : Config n) : integrand γ φ c x = 0 := by
  have z (i j : Fin n) (r u : Axis) :
      fderiv ℝ φ x (kick i j (spin r u (x i - x j))) = 0 := by
    have o : orbit (i,j,r,u) φ x = fun _ => φ x := funext fun s => a _ s x
    have b := ((chain_twice (i,j,r,u) φ x d).first 0).deriv
    rw [o] at b
    simp [orbit,tangent,hit,firstV,rel] at b
    linarith
  simp only [integrand,noise,column_spin,map_smul,map_sum,smul_eq_mul,z,mul_zero,
    sum_const_zero]

def momentum (x : Config n) := ∑ i, x i

theorem momentum_hit (l : Label n) (s : ℝ) (x : Config n) :
    momentum (hit l s x) = momentum x := by
  simp [momentum,hit,collide_apply,sum_add_distrib,kick_apply,sum_sub_distrib]

theorem momentum_smooth (a : Axis) :
    ContDiff ℝ 2 (fun x : Config n => ⟪momentum x,basis a⟫) := by
  unfold momentum
  exact (show ContDiff ℝ 2 (fun x : Config n => ∑ i, x i) by fun_prop).inner ℝ contDiff_const

end KacLandau.SDE
end

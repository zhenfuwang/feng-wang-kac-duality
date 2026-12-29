import KacLandau.IntegratedWeak

/-!
# Localization of the master equation on energy shells

A smooth function of the total energy is constant along every collision.
Multiplication by it commutes exactly with the generator, including on the
collision diagonals. No growth or singularity estimate on unbounded sets
is required for this identity.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau

variable {n : ℕ} {φ : Config n → ℝ}

/-- The full class of bounded C² test functions with bounded derivatives. -/
structure CbTwo (φ : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  bounded : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C
  first : ∃ C : ℝ, ∀ x, ‖fderiv ℝ φ x‖ ≤ C
  second : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C

theorem compact_bound {E : Type*} [NormedAddCommGroup E] {g : Config n → E}
    (d : Continuous g) (k : HasCompactSupport g) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C :=
  k.exists_bound_of_continuous d

theorem cb_of_compact (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) : CbTwo φ :=
  ⟨d,k.exists_bound_of_continuous d.continuous,
    compact_bound (d.continuous_fderiv (by decide)) (k.fderiv ℝ),
    compact_bound ((d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide))
      ((k.fderiv ℝ).fderiv ℝ)⟩

theorem CbTwo.integrable (h : CbTwo φ) (P : PDF (Config n)) : Integrable φ P.prob := by
  obtain ⟨C,b⟩ := h.bounded
  exact (integrable_const C).mono' h.smooth.continuous.aestronglyMeasurable (ae_of_all _ b)

def shellBump (k : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨k+1,k+2,by positivity,by linarith⟩

def shellCut (k : ℕ) (x : Config n) := shellBump k (energy x)

theorem shellCut_nn (k : ℕ) (x : Config n) : 0 ≤ shellCut k x := (shellBump k).nonneg

theorem shellCut_le (k : ℕ) (x : Config n) : shellCut k x ≤ 1 := (shellBump k).le_one

theorem shellCut_one (x : Config n) : ∃ k, shellCut k x = 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (energy x)
  refine ⟨k,(shellBump k).one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact hk.le.trans (le_add_of_nonneg_right zero_le_one)

theorem shellCut_support (k : ℕ) : HasCompactSupport (shellCut k : Config n → ℝ) := by
  refine HasCompactSupport.intro (shell_compact n (k+2)) fun x hx =>
    (shellBump k).zero_of_le_dist ?_
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact (not_le.mp hx).le

theorem energy_smooth : ContDiff ℝ ∞ (energy : Config n → ℝ) := by
  have h (i : Fin n) : ContDiff ℝ ∞ (fun x : Config n => kinetic (x i)) :=
    (show ContDiff ℝ ∞ (fun x : Config n => x i) by fun_prop).norm_sq ℝ
  unfold energy total
  fun_prop

theorem shellCut_smooth (k : ℕ) : ContDiff ℝ 2 (shellCut k : Config n → ℝ) :=
  ((shellBump k).contDiff.comp energy_smooth).of_le (by norm_cast)

theorem shellCut_hit (k : ℕ) (l : Label n) (x : Config n) (s) :
    shellCut k (hit l s x) = shellCut k x := by simp [shellCut,hit]

theorem shellCut_generator (γ : ℝ) (k : ℕ) :
    landauMaster γ n (shellCut k) = fun _ => 0 := by
  rw [← master_eq γ (shellCut_smooth k)]
  funext x
  have a (l : Label n) : orbit l (shellCut k) x = fun _ => shellCut k x :=
    funext (shellCut_hit k l x)
  simp [master,angular,a]

theorem shellCut_mul (γ : ℝ) (k : ℕ) (d : ContDiff ℝ 2 φ) :
    landauMaster γ n (shellCut k * φ) = shellCut k * landauMaster γ n φ := by
  rw [← master_eq (φ := shellCut k * φ) γ ((shellCut_smooth k).mul d),← master_eq γ d]
  funext x
  have g (l : Label n) : angular l (shellCut k * φ) x = shellCut k x * angular l φ x := by
    have a : orbit l (shellCut k * φ) x = fun s => shellCut k x * orbit l φ x s := by
      funext s
      simp only [orbit,Pi.mul_apply,shellCut_hit]
    have b : deriv (orbit l (shellCut k * φ) x) = fun s => shellCut k x * deriv (orbit l φ x) s := by
      funext s
      rw [a,deriv_const_mul_field]
    rw [angular,angular,b,deriv_const_mul_field]
  simp only [master,Pi.mul_apply,g,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

end KacLandau
end

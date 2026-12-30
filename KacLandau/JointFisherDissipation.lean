import KacLandau.JointFisherMaster

/-! # Integrated first variation for the unregularized master operator -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

/-- Nonpositive Fisher first variation in the range controlled by the
pointwise angular square completion. The singular diagonals are allowed. -/
theorem derivative_nonpos (lo : -2 ≤ γ) (hi : γ ≤ 2)
    (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y)
    (b : ∀ l, Integrable (tangent l (flux γ l f)))
    (a : Integrable (variation (potential f) (landauMaster γ n f))) :
    (∫ x, variation (potential f) (landauMaster γ n f) x) ≤ 0 := by
  let U (x : Config n) := (∑ l, tangent l (flux γ l f) x) / (n:ℝ)
  have h : Integrable U := (integrable_finsetSum univ (fun l _ => b l)).div_const _
  have j (l) : (∫ x, tangent l (flux γ l f) x) = 0 :=
    remove l (fun _ e => flux_diff l γ d p e) (b l)
  have e : (∫ x, U x) = 0 := by
    unfold U
    rw [integral_div,integral_finsetSum _ (fun l _ => b l)]
    simp [j]
  refine (integral_mono_ae a h ?_).trans_eq e
  filter_upwards [master_variation γ d p,
    loss_nonneg lo hi ((log_diff d p).of_le (by decide))] with x k r
  rw [k]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg (mul_pos (by norm_num) (p x)).le r)) (Nat.cast_nonneg _)

theorem density_derivative {x : Config n} {g : Config n → ℝ}
    (d : ContDiff ℝ 3 (F t).val) (p : ∀ y, 0 < F t y)
    (h : HasDerivAt (fun r => F r x) (g x) t)
    (j : ∀ i : Index n, HasDerivAt (fun r => derivative (F r) i x) (dir (unit i) g x) t) :
    HasDerivAt (fun r => density (F r) x)
      (variation (potential (F t).val) g x) t := by
  unfold density variation form
  rw [mul_sum,sum_mul,← sum_sub_distrib]
  refine HasDerivAt.fun_sum (A := fun i r => derivative (F r) i x ^ 2 / F r x) (fun i _ => ?_)
  have a := ((j i).pow 2).div h (p x).ne'
  refine a.congr_deriv ?_
  simp only [derivative,dir,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  rw [log_derivative d p]
  have b := p x
  field_simp

end JointFisher.Angular

end KacLandau
end

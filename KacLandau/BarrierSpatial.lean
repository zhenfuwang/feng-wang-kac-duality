import KacLandau.BarrierOperator

/-!
# Spatial part of the barrier argument

At a maximum of σφ − δE, angular second differences of σφ are
nonpositive by exact conservation of E. In a Cartesian unit direction
the same differences are at most 2δ. This proves the trace bound with
the full factor 6n in dimension three.
-/

noncomputable section
open Finset Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier
variable {n : ℕ} {φ : Config n → ℝ} {σ δ : ℝ} {x : Config n}

theorem angular_le (d : ContDiff ℝ 2 φ)
    (h : ∀ y, σ * φ y - δ * energy y ≤ σ * φ x - δ * energy x)
    (l : Label n) : σ * angular l φ x ≤ 0 := by
  have m (s : ℝ) : σ * orbit l φ x s ≤ σ * φ x := by
    simpa only [orbit,scale_hit_energy,sub_le_sub_iff_right] using h (hit l s x)
  have k := chain_twice l φ x d
  rw [angular,k.eq]
  refine le_of_tendsto ((centered_lim k.first k.second k.cont).const_mul σ)
    (Eventually.of_forall fun j => ?_)
  have z : orbit l φ x 0 = φ x := by simp [orbit,hit]
  rw [centered,z,← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [m (radius j),m (-radius j)])
    (sq_nonneg _)

theorem shift_energy (x : Config n) (i : Fin n) (a : Axis) (s : ℝ) :
    energy (x + s • (Pi.single i (basis a) : Config n)) = energy x + (2 * s * x i a + s ^ 2) := by
  have e (k : Fin n) : kinetic ((x + s • (Pi.single i (basis a) : Config n)) k) =
      kinetic (x k) + if k = i then 2 * s * x i a + s ^ 2 else 0 := by
    by_cases h : k = i
    · subst k
      simp [kinetic,norm_add_sq_real,real_inner_smul_right,norm_smul]
      ring
    simp [h]
  unfold energy total
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem along_line (d : ContDiff ℝ 2 φ) (x u : Config n) :
    Tendsto (fun j => centered (fun s : ℝ => φ (x + s • u)) (radius j)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x u u)) := by
  let p (s : ℝ) := fderiv ℝ φ (x + s • u) u
  let q (s : ℝ) := fderiv ℝ (fderiv ℝ φ) (x + s • u) u u
  have k (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • u) u s := by
    simpa using ((hasDerivAt_id' s).smul_const u).const_add x
  have f (s : ℝ) : HasDerivAt (fun t : ℝ => φ (x + t • u)) (p s) s :=
    (d.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)
  have h := d.fderiv_right (m := 1) (by norm_num)
  have g (s : ℝ) : HasDerivAt p (q s) s := by
    have z := ((h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)).clm_apply
      (hasDerivAt_const s u)
    simpa [p,q,Function.comp_def] using z
  have c : Continuous q := by
    have cm := h.continuous_fderiv (by decide)
    unfold q
    fun_prop
  simpa only [q,zero_smul,add_zero] using centered_lim f g c.continuousAt

theorem laplacian_le (d : ContDiff ℝ 2 φ)
    (h : ∀ y, σ * φ y - δ * energy y ≤ σ * φ x - δ * energy x) :
    σ * laplacian φ x ≤ 6 * n * δ := by
  have e (i : Fin n) (a : Axis) :
      σ * fderiv ℝ (fderiv ℝ φ) x (Pi.single i (basis a)) (Pi.single i (basis a)) ≤ 2 * δ := by
    have m (s : ℝ) := h (x + s • (Pi.single i (basis a) : Config n))
    simp only [shift_energy] at m
    refine le_of_tendsto ((along_line d x (Pi.single i (basis a))).const_mul σ)
      (Eventually.of_forall fun j => ?_)
    simp only [centered,zero_smul,add_zero,← mul_div_assoc]
    rw [div_le_iff₀ (pow_pos (radius_pos j) 2)]
    linarith [m (radius j),m (-radius j)]
  unfold laplacian
  simp only [mul_sum]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun a _ => e i a))).trans
  simp [Axis]
  linarith

theorem regularized_le (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {χ : ℝ → ℝ}
    (hχ : ∀ r, 0 ≤ χ r) (d : ContDiff ℝ 2 φ)
    (h : ∀ y, σ * φ y - δ * energy y ≤ σ * φ x - δ * energy x) :
    σ * regularized γ ε χ n φ x ≤ 6 * n * ε * δ := by
  rw [regularized_angular _ _ _ d,mul_add,mul_left_comm σ ε]
  have e : ε * (σ * laplacian φ x) ≤ 6 * n * ε * δ :=
    (mul_le_mul_of_nonneg_left (laplacian_le d h) hε).trans_eq (by ring)
  refine (add_le_of_nonpos_left ?_).trans e
  rw [mul_sum]
  refine sum_nonpos fun l _ => ?_
  rw [← mul_div_assoc,mul_left_comm σ,mul_left_comm σ]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hχ _)
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _) (angular_le d h l)))
    (Nat.cast_nonneg _)

end KacLandau.Barrier
end

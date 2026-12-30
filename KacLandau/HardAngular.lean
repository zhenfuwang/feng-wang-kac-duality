import KacLandau.HardAngularMotion

/-! # Interior invariants and exterior preimages for the hard cutoff

Inside the inactive ball a quadrupole probe is in the kernel of the collision
operator. Away from its boundary on the active side the same kind of probe
lies in the image of that operator on smooth compactly supported tests.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace KacLandau.Hard

variable {κ B : ℝ → ℝ}

theorem L0_inside (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B)
    (h : ∀ r, 1 < r → B r = 0) (x : Config 2) : L0 (quad κ B) x = 0 := by
  rw [L0_quad d b]
  rcases le_or_gt ‖z x‖ 1 with u|u
  · rw [Appendix.profile_zero _ u,zero_mul]
  have a : 1 < s x := by unfold s; nlinarith
  simp only [quad,h _ a,mul_zero,zero_mul]

/-- Reciprocal of the quadrupole eigenvalue times a radial probe. -/
private def preimageB (B : ℝ → ℝ) (r : ℝ) : ℝ :=
  B r * (Real.sqrt r)^3 / (-12 * Appendix.cutoffProfile (Real.sqrt r))

private theorem preimageB_smooth (b : ContDiff ℝ ∞ B)
    {δ : ℝ} (p : 0 < δ) (h : ∀ r, r ≤ 1 + δ → B r = 0) :
    ContDiff ℝ ∞ (preimageB B) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases le_or_gt r 1 with u|u
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show r < 1 + δ by linarith)] with a ha
    simp only [preimageB,h a ha.le,zero_mul,zero_div]
  have pos : 0 < r := zero_lt_one.trans u
  have sq : ContDiffAt ℝ ∞ Real.sqrt r :=
    (contDiffAt_id (x := r)).sqrt pos.ne'
  have a : 1 < Real.sqrt r := by
    nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg r]
  have k : 0 < Appendix.cutoffProfile (Real.sqrt r) :=
    Real.smoothTransition.pos_of_pos (sub_pos.mpr a)
  exact (b.contDiffAt.mul (sq.pow 3)).div
    (contDiffAt_const.mul (Appendix.profile_smooth.contDiffAt.comp r sq))
    (mul_ne_zero (by norm_num) k.ne')

theorem L0_outside (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B) (k : HasCompactSupport κ)
    {δ : ℝ} (p : 0 < δ) (h : ∀ r, r ≤ 1 + δ → B r = 0) :
    ∃ φ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, L0 φ x = quad κ B x := by
  have w := preimageB_smooth b p h
  refine ⟨quad κ (preimageB B),quad_smooth d w,quad_compact k _,fun x => ?_⟩
  rw [L0_quad d w]
  rcases le_or_gt ‖z x‖ 1 with u|u
  · have a : s x ≤ 1 + δ := by unfold s; nlinarith [norm_nonneg (z x)]
    rw [Appendix.profile_zero _ u,zero_mul,quad,h _ a,mul_zero,zero_mul]
  have nz := (zero_lt_one.trans u).ne'
  have c : 0 < Appendix.cutoffProfile ‖z x‖ :=
    Real.smoothTransition.pos_of_pos (sub_pos.mpr u)
  rw [quad,quad,preimageB,show Real.sqrt (s x) = ‖z x‖ from Real.sqrt_sq (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _),show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

end KacLandau.Hard
end

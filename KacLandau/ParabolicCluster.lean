import KacLandau.ParabolicTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# From the mesh estimates to strong derivatives in Hilbert space

The weak limits of consecutive differences satisfy a quadratic remainder
bound in the norm of H. This gives actual strong differentiation, at every
positive time and to every order.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Parabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x : ℕ → H} {B : ℝ}

open scoped ContDiff
variable {X : ℕ → ℕ → H} {g : Grid} {V : ℕ → ℝ → H}

def Cluster (g : Grid) (X : ℕ → ℕ → H) (V : ℕ → ℝ → H) : Prop :=
  ∀ r t, 0 < t → ∀ w, Tendsto (fun m => ⟪evaluate g X m r t,w⟫) subnet (𝓝 ⟪V r t,w⟫)

theorem Trajectory.cluster [CompleteSpace H] (a : Trajectory X B) (g : Grid) :
    ∃ V, Cluster g X V := by
  have b (r : ℕ) (t : ℝ) : ∃ u : H, 0 < t →
      ∀ w, Tendsto (fun m => ⟪evaluate g X m r t,w⟫) subnet (𝓝 ⟪u,w⟫) := by
    by_cases p : 0 < t
    · obtain ⟨u,y⟩ := hilbert_subnet (fun m => a.bound g m r p)
      exact ⟨u,fun _ => y⟩
    exact ⟨0,fun e => (p e).elim⟩
  choose V b using b
  exact ⟨V,b⟩

private theorem norm_le_pairing {v : H} (a : 0 ≤ B) (b : ∀ w : H, |⟪v,w⟫| ≤ B * ‖w‖) : ‖v‖ ≤ B := by
  by_cases h : v = 0
  · subst v
    simp only [norm_zero]
    exact a
  have e := b v
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at e
  exact le_of_mul_le_mul_right e (norm_pos_iff.mpr h)

theorem Trajectory.cost_nn (a : Trajectory X B) (r : ℕ) {t : ℝ} (p : 0 < t) :
    0 ≤ cost B t r := by
  have := (norm_nonneg _).trans (a.first 0)
  unfold cost
  positivity

theorem Cluster.bound (c : Cluster g X V) (a : Trajectory X B) (r : ℕ) {t : ℝ} (p : 0 < t) :
    ‖V r t‖ ≤ cost B t r := by
  refine norm_le_pairing (a.cost_nn _ p) fun w => le_of_tendsto' (c r t p w).abs fun m => ?_
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (a.bound _ _ _ p) (norm_nonneg _))

theorem Cluster.expansion (c : Cluster g X V) (a : Trajectory X B) (r : ℕ)
    {δ s t : ℝ} (p : 0 < δ) (u : δ ≤ s) (v : δ ≤ t) :
    ‖V r s - V r t - (s-t) • V (r+1) t‖ ≤ |s-t|^2 * cost B δ (r+2) := by
  refine norm_le_pairing (mul_nonneg (sq_nonneg _) (a.cost_nn _ p)) fun w => ?_
  simp only [inner_sub_left,real_inner_smul_left,mul_assoc]
  have h := ((double g).time_lim (p.le.trans u)).sub ((double g).time_lim (p.le.trans v))
  exact le_of_tendsto_of_tendsto'
    (((c r s (p.trans_le u) w).sub (c r t (p.trans_le v) w)).sub
      (h.mul (c (r+1) t (p.trans_le v) w))).abs
    ((h.abs.pow 2).mul_const _) (fun m => a.expansion g m r w p u v)

theorem Cluster.deriv (c : Cluster g X V) (a : Trajectory X B) (r : ℕ)
    {t : ℝ} (p : 0 < t) : HasDerivAt (V r) (V (r+1) t) t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun s => |s-t| * cost B (t/2) (r+2)) (𝓝[≠] t) (𝓝 0) := by
    simpa using ((show Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const t).abs.mul_const
        (cost B (t/2) (r+2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (half_lt_self p))] with s hs e
  have z : s - t ≠ 0 := sub_ne_zero.mpr (show s ≠ t from hs)
  have eq : slope (V r) t s - V (r+1) t =
      (s-t)⁻¹ • (V r s - V r t - (s-t) • V (r+1) t) := by
    simp only [slope_def_module,smul_sub,inv_smul_smul₀ z]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_eq_div,div_le_iff₀ (abs_pos.mpr z)]
  exact (c.expansion a r (half_pos p) (show t/2 < s from e).le
    (half_lt_self p).le).trans_eq (by ring)

theorem Cluster.smooth (c : Cluster g X V) (a : Trajectory X B) (r : ℕ) :
    ContDiffOn ℝ ∞ (V r) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing r with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ ht => (c.deriv a r ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ ht => (c.deriv a r ht).differentiableAt.differentiableWithinAt,
      by simp, (ih (r+1)).congr ?_⟩
    exact fun _ ht => (c.deriv a r ht).deriv

end KacLandau.Parabolic
end

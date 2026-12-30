import KacLandau.PrintedControl
import KacLandau.PrintedLossIntegral

/-! # Pointwise bounds for a mixed test under the Coulomb operator

On its active set the distance between the two particles is at least
one and at least half the norm of the outer particle. This gives the
same inverse-distance bound for both the diffusion and the drift.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Parabolic
open MaxwellMolecules Finset
variable {A K b L : ℝ} {φ : Plane → ℝ}

private theorem sum_bound {n : ℕ} {f : Fin n → ℝ} {B : ℝ}
    (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ (n:ℝ)*B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => |f i|) B (fun i _ => h i)

private theorem unit_second (d : ContDiff ℝ 2 φ) (h : Ctrl unit L 2 φ)
    (x : Plane) (i j : Index 2) :
    |fderiv ℝ (fderiv ℝ φ) x (unit i) (unit j)| ≤ L := by
  rw [← dd,← dir_dir _ _ _ d]
  exact ((h.2 j).2 i) x

private theorem grad_bound (h : Ctrl unit L 2 φ) (i j : Fin 2) (x : Plane) (r : Axis) :
    |relGrad i j φ x r| ≤ 2*L := by
  change |fderiv ℝ φ x (unit (i,r) - unit (j,r))| ≤ _
  rw [map_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add ((h.2 (i,r)).1 x) ((h.2 (j,r)).1 x))

private theorem hess_bound (d : ContDiff ℝ 2 φ) (h : Ctrl unit L 2 φ)
    (i j : Fin 2) (x : Plane) (r s : Axis) :
    |relHess i j φ x r s| ≤ 4*L := by
  change |fderiv ℝ (fderiv ℝ φ) x (unit (i,r) - unit (j,r)) (unit (i,s) - unit (j,s))| ≤ _
  simp only [map_sub,_root_.sub_apply]
  have l := unit_second d h x
  rw [show 4*L = L+L+(L+L) by ring]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (l _ _) (l _ _)))
    ((abs_sub _ _).trans (add_le_add (l _ _) (l _ _))))

private theorem coefficient_bound {z : Velocity} {Y : ℝ} (p : 0 < Y)
    (u : 1 ≤ ‖z‖) (v : Y ≤ 2 * ‖z‖) :
    (∀ i j, |diffusion (-3) z i j| ≤ 4 * Y⁻¹) ∧ (∀ i, |drift (-3) z i| ≤ 4 * Y⁻¹) := by
  have m := zero_lt_one.trans_le u
  have a : 2 * (‖z‖ ^ (-3 : ℝ) * ‖z‖^2) ≤ 4 * Y⁻¹ := by
    rw [Real.rpow_neg m.le,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    field_simp
    linarith
  exact ⟨fun i j => (diffusion_le _ z i j).trans a,
    fun i => (drift_le _ z i).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ ‖z‖^2 by nlinarith)
        (Real.rpow_nonneg m.le _)) (by norm_num)).trans a)⟩

private theorem pair_bound (d : ContDiff ℝ 2 φ) (h : Ctrl unit L 2 φ)
    (x : Plane) (i j : Fin 2) {Y : ℝ} (p : 0 < Y)
    (u : 1 ≤ ‖x i - x j‖) (v : Y ≤ 2 * ‖x i - x j‖) :
    |pairOp (-3) (x i - x j) (relGrad i j φ x) (relHess i j φ x)| ≤
      192 * L * Y⁻¹ := by
  obtain ⟨a,r⟩ := coefficient_bound p u v
  rw [pairOp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have y : |contract (diffusion (-3) (x i - x j)) (relHess i j φ x)| ≤
      ((3:ℕ):ℝ) * (3 * ((4*Y⁻¹)*(4*L))) := by
    unfold contract
    refine sum_bound fun r => ?_
    refine (sum_bound (B := (4*Y⁻¹)*(4*L)) (fun s => ?_)).trans_eq (by norm_num)
    rw [abs_mul]
    exact mul_le_mul (a _ _) (hess_bound d h _ _ _ _ _) (abs_nonneg _) (by positivity)
  have z : |dot (drift (-3) (x i - x j)) (relGrad i j φ x)| ≤
      ((3:ℕ):ℝ) * ((4*Y⁻¹)*(2*L)) := by
    unfold dot
    refine sum_bound fun s => ?_
    rw [abs_mul]
    exact mul_le_mul (r _) (grad_bound h _ _ _ _) (abs_nonneg _) (by positivity)
  exact (add_le_add y (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by push_cast; ring)

private theorem op_active (a : 1 ≤ A) (k : 2*A+2 ≤ K)
    (e : b ∈ Ioc (0:ℝ) 1) (l : 0 < L)
    (d : ContDiff ℝ 2 φ) (h : Ctrl unit L 2 φ) (i : Fin 2) (x : Plane)
    (r : ‖x i‖ ≤ A) (t : K ≤ ‖x (other i)‖) :
    |op b φ x| ≤ 192 * L * ‖x (other i)‖⁻¹ + (b^6)^2 * (6*L) := by
  have p : 0 < ‖x (other i)‖ := by linarith
  have estimate (j m : Fin 2) :
      |step b (‖x j - x m‖/1) *
        pairOp (-3) (x j - x m) (relGrad j m φ x) (relHess j m φ x)| ≤
        192 * L * ‖x (other i)‖⁻¹ := by
    by_cases y : j = m
    · rw [y,sub_self,norm_zero,zero_div,step_zero _ _ zero_le_one,zero_mul,abs_zero]
      positivity
    have eq : ‖x j - x m‖ = ‖x (other i) - x i‖ := by
      have := other_ne i
      rcases show j = other i ∧ m = i ∨ j = i ∧ m = other i by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact norm_sub_rev _ _
    rw [abs_mul,abs_of_nonneg (step_unit e _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (step_unit e _).2).trans ?_
    have u := norm_sub_norm_le (x (other i)) (x i)
    exact pair_bound d h x j m p (by linarith) (by linarith)
  have u : |laplacian φ x| ≤ 6*L := by
    unfold laplacian
    refine (sum_bound (B := (↑(3:ℕ):ℝ) * L) (fun j => ?_)).trans_eq (by push_cast; ring)
    exact sum_bound fun r => unit_second d h x (j,r) (j,r)
  simp only [op,regularized,one_mul,add_sub_cancel_right]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*↑(2:ℕ))]
    exact (div_le_div_of_nonneg_right (sum_bound (fun j => sum_bound (estimate j)))
      (by positivity : (0:ℝ) ≤ 2*↑(2:ℕ))).trans_eq (by push_cast; ring)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left u (sq_nonneg _)

private theorem op_vanish (b : ℝ) (i : Fin 2)
    (z : ∀ x : Plane, A < ‖x i‖ ∨ ‖x (other i)‖ < K ∨ 3 < (b^6)^2*‖x (other i)‖ →
      φ x = 0)
    (x : Plane) (u : A < ‖x i‖ ∨ ‖x (other i)‖ < K ∨ 3 < (b^6)^2*‖x (other i)‖) :
    op b φ x = 0 := by
  have c (j : Fin 2) : Continuous (fun y : Plane => ‖y j‖) := by fun_prop
  have w : φ =ᶠ[𝓝 x] fun _ => 0 := by
    rcases u with v|v|v
    · filter_upwards [(c i).continuousAt.eventually (lt_mem_nhds v)] with y hy
      exact z y (.inl hy)
    · filter_upwards [(c (other i)).continuousAt.eventually (gt_mem_nhds v)] with y hy
      exact z y (.inr (.inl hy))
    filter_upwards [((c (other i)).const_mul ((b^6)^2)).continuousAt.eventually
      (lt_mem_nhds v)] with y hy
    exact z y (.inr (.inr hy))
  simp [op,regularized,laplacian,pairOp,contract,dot,relGrad,relHess,w.fderiv_eq,
    (w.fderiv (𝕜 := ℝ)).fderiv_eq]

theorem op_pointwise (a : 1 ≤ A) (k : 2*A+2 ≤ K)
    (e : b ∈ Ioc (0:ℝ) 1) (l : 0 < L) (d : ContDiff ℝ 2 φ) (h : Ctrl unit L 2 φ)
    (i : Fin 2)
    (z : ∀ x : Plane, A < ‖x i‖ ∨ ‖x (other i)‖ < K ∨ 3 < (b^6)^2*‖x (other i)‖ → φ x = 0) :
    (∀ x, |op b φ x| ≤ 10000*L) ∧
    (∀ x, |op b φ x| ≤ (10000*L)*((b^6)^2 + ‖x (other i)‖⁻¹)) ∧
    ∀ x, A < ‖x i‖ ∨ 3 < (b^6)^2*‖x (other i)‖ → op b φ x = 0 := by
  have active (x : Plane) (v : op b φ x ≠ 0) :
      1 ≤ ‖x (other i)‖ ∧
        |op b φ x| ≤ 192 * L * ‖x (other i)‖⁻¹ + (b^6)^2 * (6*L) := by
    have u := mt (op_vanish b i z x) v
    push Not at u
    exact ⟨by linarith only [a,k,u.2.1],op_active a k e l d h i x u.1 u.2.1⟩
  refine ⟨fun x => ?_,fun x => ?_,fun x r => ?_⟩
  · by_cases v : op b φ x = 0
    · rw [v,abs_zero]; positivity
    obtain ⟨p,y⟩ := active x v
    have t := pow_le_one₀ (pow_nonneg e.1.le 6) (pow_le_one₀ e.1.le e.2) (n := 2)
    refine y.trans ?_
    have u := mul_le_of_le_one_right (by positivity : 0 ≤ 192*L) (inv_le_one_of_one_le₀ p)
    have w := mul_le_of_le_one_left (by positivity : 0 ≤ 6*L) t
    linarith only [u,w,l]
  · by_cases v : op b φ x = 0
    · rw [v,abs_zero]; positivity
    refine (active x v).2.trans ?_
    linarith only [show 0 ≤ L*‖x (other i)‖⁻¹ by positivity,show 0 ≤ (b^6)^2*L by positivity]
  exact op_vanish b i z x (r.imp_right Or.inr)

end KacLandau.Appendix.Printed
end

import KacLandau.JointRecoveryFrequency

/-! # Strong convergence of the smoothed generators on compact tests -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


abbrev operator (γ ε : ℝ) (n : ℕ) := regularized 0 ε (soft γ ε) n

def edge (γ ε : ℝ) (φ : Config n → ℝ) (i j : Fin n) (x : Config n) :=
  soft γ ε (‖x i - x j‖/ε) * edgeAction 0 φ i j x

theorem edge_bound (e : ε ∈ Ioc (0:ℝ) 1) (i j : Fin n) (x : Config n) :
    |edge γ ε φ i j x| ≤ |edgeAction 0 φ i j x| + |edgeAction γ φ i j x| := by
  by_cases h : x i = x j
  · simp [edge,edgeAction,h,pairOp,contract,dot]
  have p := norm_sub_pos_iff.mpr h
  have a : 0 ≤ soft γ ε (‖x i - x j‖/ε) := by
    unfold soft
    positivity
  rw [edge,abs_mul,abs_of_nonneg a,homogeneous γ,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg p.le _)]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right
    (frequency_bound p e γ) (abs_nonneg (edgeAction 0 φ i j x))

theorem generator_limit (d : Sizes r) (γ : ℝ) (φ : Config n → ℝ) (x : Config n) :
    Tendsto (fun m => operator γ (r m) n φ x) atTop (𝓝 (landauMaster γ n φ x)) := by
  have a (i j : Fin n) : Tendsto (fun m => edge γ (r m) φ i j x)
      atTop (𝓝 (edgeAction γ φ i j x)) := by
    by_cases h : x i = x j
    · simp [edge,edgeAction,h,pairOp,contract,dot]
    rw [homogeneous γ]
    exact (frequency_limit (norm_sub_pos_iff.mpr h) d γ).mul_const _
  have b := (tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => a i j).div_const (2*(n:ℝ))
  simpa only [zero_mul,add_zero,operator,regularized,landauMaster,edgeAction,edge] using
    b.add (d.small.mul_const (laplacian φ x))

theorem domination (hr : ∀ m, r m ∈ Ioc (0:ℝ) 1) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    ∃ B : Config n → ℝ, Integrable B ∧ ∀ m,
      Integrable (operator γ (r m) n φ) ∧ ∀ x, |operator γ (r m) n φ x| ≤ B x := by
  have dom (b : ℝ) (l : -3 ≤ b) (u : b ≤ 1) := domain_of_orbits l u
    (d.continuous.integrable_of_hasCompactSupport k) (fun i => compact_orbit i φ d k)
  have j := (laplacian_cont d).integrable_of_hasCompactSupport (laplacian_compact k)
    (μ := volume)
  let D (i v : Fin n) := fun x => |edgeAction 0 φ i v x| + |edgeAction γ φ i v x|
  have z (i v) := (dom 0 (by norm_num) (by norm_num)).edge_integrable d i v
  have l (i v) : Integrable (D i v) :=
    (z i v).abs.add ((dom _ lo hi).edge_integrable d i v).abs
  let B (x : Config n) := (∑ i, ∑ v, D i v x)/(2*(n:ℝ)) + |laplacian φ x|
  refine ⟨B,((integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun v _ => l i v).div_const _).add j.abs,fun m => ⟨?_,?_⟩⟩
  · refine (Integrable.div_const (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun v _ => ?_) _).add (j.const_mul _)
    have a : Measurable (fun x : Config n => soft γ (r m) (‖x i - x v‖ / r m)) := by
      unfold soft
      fun_prop
    exact (l i v).mono' (a.aestronglyMeasurable.mul (z i v).1)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (edge_bound (hr m) i v x))
  intro x
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => edge_bound (hr m) i v x))) (by positivity)
  rw [abs_mul,abs_of_pos (hr m).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hr m).2

theorem generator_lOne (s : Sizes r) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Tendsto (fun m => lOne (operator γ (r m) n φ - landauMaster γ n φ)) atTop (𝓝 0) := by
  obtain ⟨B,i,b⟩ := domination s.range lo hi d k
  have j := (master_consistent lo hi n φ d k).int'
  unfold lOne
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => (((b m).1.sub j).abs).1) (i.add j.abs)
    (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((b m).2 x) le_rfl)
  simpa only [sub_self,abs_zero,Pi.sub_apply] using ((generator_limit s γ φ x).sub_const
    (landauMaster γ n φ x)).abs

end KacLandau.JointFisher.Recovery
end

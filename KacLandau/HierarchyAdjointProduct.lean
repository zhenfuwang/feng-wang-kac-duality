import KacLandau.Viscosity
import KacLandau.BarrierAdjoint
import KacLandau.AngularIntegral
import KacLandau.HierarchyGradient

/-!
# The second-order product rule for one collision edge

The relative derivatives act on both factors. Symmetry of the Landau
matrix identifies the two mixed terms, giving the factor two in the
weighted adjoint.
-/

noncomputable section
open MeasureTheory Finset Filter
namespace KacLandau.Hierarchy.Rows

variable {R : ℕ} {U V : Config R → ℝ} {i j : Fin R} {P : PDF Velocity} {γ : ℝ}

theorem edgeAction_mul (γ : ℝ) (d : ContDiff ℝ 2 U) (e : ContDiff ℝ 2 V)
    (i j : Fin R) (x : Config R) :
    edgeAction γ (fun y => U y * V y) i j x =
      U x * edgeAction γ V i j x + V x * edgeAction γ U i j x +
        2 * form (diffusion γ (x i - x j)) (relGrad i j V x) (relGrad i j U x) := by
  let A := diffusion γ (x i - x j)
  let B := drift γ (x i - x j)
  have g (k : Axis) : relGrad i j (fun y => U y * V y) x k =
      U x * relGrad i j V x k + V x * relGrad i j U x k :=
    dir_mul _ _ (d.differentiable (by decide)) (e.differentiable (by decide))
  have h (k l : Axis) : relHess i j (fun y => U y * V y) x k l =
      U x * relHess i j V x k l + relGrad i j V x l * relGrad i j U x k +
      (V x * relHess i j U x k l + relGrad i j U x l * relGrad i j V x k) :=
    dd_mul _ _ _ d e
  have p : dot B (relGrad i j (fun y => U y * V y) x) =
      U x * dot B (relGrad i j V x) + V x * dot B (relGrad i j U x) := by
    simp only [dot,g,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have q : contract A (relHess i j (fun y => U y * V y) x) =
      U x * contract A (relHess i j V x) + V x * contract A (relHess i j U x) +
      form A (relGrad i j U x) (relGrad i j V x) +
      form A (relGrad i j V x) (relGrad i j U x) := by
    simp only [form,KacLandau.outer,contract,h,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold A at q
  unfold B at p
  simp only [edgeAction,pairOp,p,q,diffusion_form_symm γ (x i - x j)
    (relGrad i j U x) (relGrad i j V x)]
  ring

theorem edgeAction_tensor (ne : i ≠ j) (d : Profile P.val) (s : SupportedPair γ P) :
    ∀ᵐ x : Config R, edgeAction γ (P.tensor R).val i j x =
      P.tensor R x * ratio γ P (x i,x j) := by
  have h := pair_ae ne (p := fun z => (P z.1 * P z.2) * ratio γ P z =
    raw γ P.val z.1 z.2) s
  filter_upwards [h] with x hx
  change P (x i) * P (x j) * ratio γ P (x i,x j) = raw γ P.val (x i) (x j) at hx
  rw [edgeAction,relGrad_tensor P x ne d,relHess_tensor P x ne d,scale_pairOp,
    tensor_split P x ne,mul_assoc,hx]
  rfl

theorem density_derivative (P : PDF Velocity) (v : Velocity) (k : Axis) :
    P v * (dx k P.val v / P v) = grad P.val v k := by
  by_cases h : P v = 0
  · have m : IsLocalMin P.val v := Eventually.of_forall fun w => h.le.trans (P.nonneg w)
    rw [h,zero_mul,grad,dir,m.fderiv_eq_zero]
    rfl
  exact mul_div_cancel₀ _ h

theorem relative_density_derivative (ne : i ≠ j) (d : Profile P.val) (x : Config R) (k : Axis) :
    relGrad i j (P.tensor R).val x k =
      P.tensor R x * (dx k P.val (x i) / P (x i) - dx k P.val (x j) / P (x j)) := by
  rw [relGrad_tensor P x ne d,tensor_split P x ne]
  simp only [pairGrad]
  rw [← density_derivative P (x i) k,← density_derivative P (x j) k]
  ring

open Barrier
open scoped Topology

private theorem edge_truncated (γ ε : ℝ) (χ : ℝ → ℝ)
    {V : Config R → ℝ} (e : ContDiff ℝ 2 V)
    (i j : Fin R) (a : ∀ l : Label R,
      Integrable (fun x => Barrier.rate γ ε χ l x * U x * angular l V x)) :
    (∫ x, χ (‖x i - x j‖ / ε) * (U x * edgeAction γ V i j x)) / (2 * R) =
      ∑ k, ∑ l, ∫ x, Barrier.rate γ ε χ (i,j,k,l) x * U x * angular (i,j,k,l) V x := by
  have r (x : Config R) : χ (‖x i - x j‖ / ε) * (U x * edgeAction γ V i j x) / (2 * R) =
      ∑ k, ∑ l, Barrier.rate γ ε χ (i,j,k,l) x * U x * angular (i,j,k,l) V x := by
    have z (k l : Axis) : angular (i,j,k,l) V x =
        jet (x i - x j) k l (relGrad i j V x) (relHess i j V x) := by
      rw [angular_eq _ _ _ e]
      exact jet_eval (kick i j) (fderiv ℝ V x) (fderiv ℝ (fderiv ℝ V) x) _ _ _
    have q := jet_sum γ (x i - x j) (relGrad i j V x) (relHess i j V x)
    simp only [← mul_sum] at q
    simp only [z,Barrier.rate,rel,← mul_sum,edgeAction]
    rw [show pairOp γ (x i - x j) (relGrad i j V x) (relHess i j V x) =
      2 * (‖x i - x j‖ ^ γ * ∑ k, ∑ l, jet (x i - x j) k l (relGrad i j V x)
      (relHess i j V x)) by linarith]
    ring
  rw [← integral_div]
  simp_rw [r]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => a (i,j,k,l)))]
  exact sum_congr rfl fun k _ => integral_finsetSum _ (fun l _ => a (i,j,k,l))

private theorem edge_limit {χ : ℝ → ℝ} (h : Truncation χ) {V : Config R → ℝ}
    (u : Integrable (fun x => U x * edgeAction γ V i j x)) :
    Tendsto (fun m => ∫ x, χ (‖x i - x j‖ / radius m) * (U x * edgeAction γ V i j x))
      atTop (𝓝 (∫ x, U x * edgeAction γ V i j x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    (h.meas.comp (((measurable_pi_apply i).sub (measurable_pi_apply j)).norm.div_const
      (radius m))).aestronglyMeasurable.mul u.1) u.norm (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (h.unit _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.unit _).2
  exact ((truncate_edge (γ := γ) (φ := V) h i j x).const_mul (U x)).congr fun m =>
    mul_left_comm _ _ _

/-- Integration by parts for a single singular edge with one compact factor. -/
theorem edge_symmetry {V : Config R → ℝ} (d : ContDiff ℝ 2 U) (e : ContDiff ℝ 2 V)
    (k : HasCompactSupport U)
    (u : Integrable (fun x => U x * edgeAction γ V i j x))
    (v : Integrable (fun x => V x * edgeAction γ U i j x)) :
    (∫ x, U x * edgeAction γ V i j x) = ∫ x, V x * edgeAction γ U i j x := by
  let χ (r : ℝ) := max 0 (min 1 (r-1))
  have h : Truncation χ := by
    refine ⟨by unfold χ; fun_prop,fun r => ⟨le_max_left _ _,max_le zero_le_one
      (min_le_left _ _)⟩,fun r hr => ?_⟩
    simp [χ,min_eq_left (show 1 ≤ r - 1 by linarith)]
  have s : (2 : ℝ) * R ≠ 0 := mul_ne_zero (by norm_num)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i)))
  apply tendsto_nhds_unique (edge_limit h u)
  refine (edge_limit h v).congr fun m => ?_
  have c := rate_cont (n := R) γ (radius_pos m) (χ := χ) (by unfold χ; fun_prop)
    (fun r hr _ => max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hr)))
  apply (div_left_inj' s).mp
  rw [edge_truncated (U := V) γ _ _ d i j (fun l =>
    (((c l).mul e.continuous).mul (angular_cont l d)).integrable_of_hasCompactSupport
      (angular_compact l d k).mul_left),
    edge_truncated (U := U) γ _ _ e i j (fun l =>
    (((c l).mul d.continuous).mul (angular_cont l e)).integrable_of_hasCompactSupport
      k.mul_left.mul_right)]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    (rate_symmetry (i,j,a,b) (c _) d e k).symm

end KacLandau.Hierarchy.Rows
end

import KacLandau.HierarchyAdjoint
import KacLandau.HierarchyAdjointProduct

/-!
# Identification of the weighted hierarchy adjoint on each collision edge

The second-order term with both derivatives on the reference density
uses the supported pair identity. In the two mixed terms it is enough that
the first derivative of a nonnegative density vanishes at every zero.
The identity therefore holds almost everywhere for Lebesgue measure, even
when the reference law has a nontrivial zero set.
-/

noncomputable section
open MeasureTheory Finset Filter
namespace KacLandau.Hierarchy.Rows

variable {R : ℕ} {U : Config R → ℝ} {i j : Fin R} {P : PDF Velocity}
    {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem weightedEdge_expand (γ : ℝ) (P : PDF Velocity) (i j : Fin R)
    (U : Config R → ℝ) (x : Config R) :
    weightedEdge γ P i j U x =
      U x * ratio γ P (x i,x j) + edgeAction γ U i j x +
        2 * form (diffusion γ (x i - x j))
          (fun k => dx k P.val (x i) / P (x i) - dx k P.val (x j) / P (x j))
          (relGrad i j U x) := by
  have b : (∑ k, (2 * relGrad i j U x k) * drift γ (x i - x j) k) =
      2 * dot (drift γ (x i - x j)) (relGrad i j U x) := by
    rw [dot,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [weightedEdge,b,edgeAction,pairOp]
  rw [add_assoc (U x * _) _ _,add_assoc (U x * _) _ _]
  congr 1
  rw [add_comm (contract _ _),add_assoc]
  congr 1
  simp only [form,KacLandau.outer,contract,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [cross]
  rw [← neg_sub (x i) (x j),diffusion_neg]
  ring

theorem weightedEdge_identity (ne : i ≠ j) (d : Profile P.val) (s : SupportedPair γ P)
    (c : ContDiff ℝ 2 U) :
    ∀ᵐ x : Config R, edgeAction γ (fun y => U y * P.tensor R y) i j x =
      P.tensor R x * weightedEdge γ P i j U x := by
  filter_upwards [edgeAction_tensor ne d s] with x hx
  have r : form (diffusion γ (x i - x j)) (relGrad i j (P.tensor R).val x) (relGrad i j U x) =
      P.tensor R x * form (diffusion γ (x i - x j))
        (fun k => dx k P.val (x i) / P (x i) - dx k P.val (x j) / P (x j))
        (relGrad i j U x) := by
    simp only [form,contract,KacLandau.outer,relative_density_derivative ne d,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [edgeAction_mul γ c (d.tensor_smooth R),hx,weightedEdge_expand,r]
  ring

theorem weightedEdge_reference (h : Reference γ f a) (ht : 0 < t)
    (ne : i ≠ j) (c : ContDiff ℝ 2 U) :
    ∀ᵐ x : Config R, edgeAction γ (fun y => U y * (f t).tensor R y) i j x =
      (f t).tensor R x * weightedEdge γ (f t) i j U x :=
  weightedEdge_identity ne (h.profile ht) (h.support ht) c

theorem adjoint_edge (h : Reference γ f a) (ht : 0 < t) (p q : Fin R)
    {W : ℝ → Config R → ℝ} (c : ContDiff ℝ 2 (W t)) (i j : Fin R) :
    ∀ᵐ x : Config R, edgeAction γ (fun y => W t y * (f t).tensor R y) i j x =
      (f t).tensor R x * adjoint γ f a p q W (.edge i j) t x := by
  by_cases e : i = j
  · subst j
    exact ae_of_all _ fun x => by simp [adjoint,edgeAction,pairOp,contract,dot]
  simpa only [adjoint,ite_eq_right e] using weightedEdge_reference h ht e c

/-- Pairing with any spatial multiplier uses precisely the reference
product measure from the hierarchy. -/
theorem weightedEdge_integral (h : Reference γ f a) (ht : 0 < t)
    (ne : i ≠ j) (c : ContDiff ℝ 2 U) (V : Config R → ℝ) :
    (∫ x, V x * edgeAction γ (fun y => U y * (f t).tensor R y) i j x) =
      ∫ x, V x * weightedEdge γ (f t) i j U x ∂law R (f t).prob := by
  rw [← PDF.prob_tensor,PDF.expect]
  apply integral_congr_ae
  filter_upwards [weightedEdge_reference h ht ne c] with x hx
  rw [hx,mul_left_comm]

/-- Summing the edge formula recovers the master operator, including
the diagonal convention and the ordered-pair normalization. -/
theorem adjoint_master (h : Reference γ f a) (ht : 0 < t) (p q : Fin R)
    {W : ℝ → Config R → ℝ} (c : ContDiff ℝ 2 (W t)) :
    ∀ᵐ x : Config R, landauMaster γ R (fun y => W t y * (f t).tensor R y) x =
      (f t).tensor R x * ((∑ i, ∑ j, adjoint γ f a p q W (.edge i j) t x) / (2 * R)) := by
  have b : ∀ᵐ x : Config R, ∀ i j,
      edgeAction γ (fun y => W t y * (f t).tensor R y) i j x =
      (f t).tensor R x * adjoint γ f a p q W (.edge i j) t x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => adjoint_edge h ht p q c i j
  filter_upwards [b] with x hx
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (· / (2 * (R : ℝ))) (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => hx i j

/-- The differential entries of the fourteen-integral table agree with
the corresponding unweighted collision integrals over space and time. -/
theorem adjoint_edge_table (h : Reference γ f a) (p q : Fin R)
    {W : ℝ → Config R → ℝ} {T : ℝ} (c : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (W t))
    (v : Levels) (s : Labels R) (i j : Fin R) :
    spatialTable f T (adjoint γ f a p q W) v (.edge i j) s =
      ∫ t in Set.Icc 0 T, ∫ x, v s.card t (x ∘ slot s) *
        edgeAction γ (fun y => W t y * (f t).tensor R y) i j x := by
  unfold spatialTable
  rw [← restrict_Ioc_eq_restrict_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [← PDF.prob_tensor,PDF.expect]
  apply integral_congr_ae
  filter_upwards [adjoint_edge h ht.1 p q (c t ht) i j] with x hx
  rw [hx,mul_left_comm]

/-- Genuine integration by parts for a single edge of the hierarchy.
Compact spatial tests require no extra integrability conditions, including
at the Coulomb endpoint. -/
theorem weightedEdge_ibp (h : Reference γ f a) (ht : 0 < t)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (ne : i ≠ j)
    {V : Config R → ℝ} (d : ContDiff ℝ 2 U) (e : ContDiff ℝ 2 V)
    (k : HasCompactSupport U) (l : HasCompactSupport V) :
    (∫ x, U x * edgeAction γ V i j x ∂law R (f t).prob) =
      ∫ x, V x * weightedEdge γ (f t) i j U x ∂law R (f t).prob := by
  let W (x : Config R) := U x * (f t).tensor R x
  have c : ContDiff ℝ 2 W := d.mul ((h.profile ht).tensor_smooth R)
  have b : HasCompactSupport W := k.mul_right
  have m {A B : Config R → ℝ} (da : ContDiff ℝ 2 A) (db : ContDiff ℝ 2 B)
      (ka : HasCompactSupport A) (kb : HasCompactSupport B) :
      Integrable (fun x => A x * edgeAction γ B i j x) := by
    have dom := domain_of_orbits lo hi (db.continuous.integrable_of_hasCompactSupport kb)
      (fun r => compact_orbit r B db kb)
    obtain ⟨C,y⟩ := ka.exists_bound_of_continuous da.continuous
    exact (dom.edge_integrable db i j).bdd_mul da.continuous.aestronglyMeasurable (ae_of_all _ y)
  rw [← weightedEdge_integral h ht ne d V,← PDF.prob_tensor,PDF.expect]
  refine Eq.trans ?_ (edge_symmetry c e b (m c e b l) (m e c l b))
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [W]; ring)

end KacLandau.Hierarchy.Rows
end

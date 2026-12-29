import KacLandau.SDEDriverSimple

/-!
# The stochastic integral on the closed subspace of observable noise

The channel vectors need not have full rank. Closing the graph of the
integral gives the isometry on their closed linear span without any rank
hypothesis. Directions orthogonal to this span are not driven by the
observed martingales.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] {ι : Type*} {H : ι → E} {K : ι → F}

private theorem span_gram (g : ∀ i j, ⟪H i,H j⟫ = ⟪K i,K j⟫)
    (x y : E × F)
    (hx : x ∈ Submodule.span ℝ (range (fun i => (H i,K i))))
    (hy : y ∈ Submodule.span ℝ (range (fun i => (H i,K i)))) :
    ⟪x.1,y.1⟫ = ⟪x.2,y.2⟫ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨j,rfl⟩ := hz; exact g i j
    | zero => simp
    | add _ _ _ _ u v => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,u,v]
    | smul _ _ _ u => simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,u]
  | zero => simp
  | add _ _ _ _ u v => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,u,v]
  | smul _ _ _ u => simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,u]

/-- Extension from a Gram identity. The residual channel map is an orthogonal
projection. Its contribution vanishes on every original observable. -/
theorem split_isometry [CompleteSpace E] [CompleteSpace F]
    (g : ∀ i j, ⟪H i,H j⟫ = ⟪K i,K j⟫) :
    ∃ (I : E →L[ℝ] F) (D : E →L[ℝ] E),
      (∀ i, I (H i) = K i ∧ D (H i) = 0) ∧
      (∀ x y, ⟪I x,I y⟫ + ⟪D x,D y⟫ = ⟪x,y⟫) ∧
      (∀ x, D (D x) = D x) ∧ (∀ x, I (D x) = 0) ∧
      (∀ x, (x-D x,I x) ∈ (Submodule.span ℝ (range (fun i => (H i,K i)))).topologicalClosure) := by
  let S := Submodule.span ℝ (range (fun i => (H i,K i)))
  let G := S.topologicalClosure
  have eq : EqOn (fun z : E × F => ‖z.1‖) (fun z => ‖z.2‖) (S : Set (E × F)) := by
    intro x hx
    have k := span_gram g x x hx hx
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at k
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp k
  have w (z : G) : ‖z.val.1‖ = ‖z.val.2‖ :=
    eq.closure continuous_fst.norm continuous_snd.norm z.2
  let P : G →ₗᵢ[ℝ] E := {
    toLinearMap := (LinearMap.fst ℝ E F).comp G.subtype
    norm_map' := fun z => by
      change ‖z.val.1‖ = ‖z.val‖
      rw [Prod.norm_def,w,max_self] }
  let Q : G →ₗᵢ[ℝ] F := {
    toLinearMap := (LinearMap.snd ℝ E F).comp G.subtype
    norm_map' := fun z => by
      change ‖z.val.2‖ = ‖z.val‖
      rw [Prod.norm_def,w,max_self] }
  have : IsClosed (G : Set (E × F)) := S.isClosed_topologicalClosure
  have : CompleteSpace G := IsClosed.completeSpace_coe
  let L := P.toLinearMap.range
  have : IsClosed (L : Set E) := P.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace L := IsClosed.completeSpace_coe
  let J : L →ₗᵢ[ℝ] F := Q.comp P.equivRange.symm.toLinearIsometry
  let I := J.toContinuousLinearMap.comp L.orthogonalProjectionOnto
  let D := ContinuousLinearMap.id ℝ E - L.starProjection
  have Z (x : E) : L.orthogonalProjectionOnto (D x) = 0 :=
    L.orthogonalProjectionOnto_apply_of_mem_orthogonal (L.sub_starProjection_mem_orthogonal x)
  refine ⟨I,D,?_,?_,?_,?_,?_⟩
  · intro i
    let y : G := ⟨(H i,K i),S.le_topologicalClosure (Submodule.subset_span (mem_range_self i))⟩
    change I (P.equivRange y).val = Q y ∧
      (P.equivRange y).val - L.starProjection (P.equivRange y).val = 0
    rw [L.starProjection_mem_subspace_eq_self,sub_self]
    change J (L.orthogonalProjectionOnto (P.equivRange y).val) = Q y ∧ _
    rw [L.orthogonalProjectionOnto_mem_subspace_eq_self]
    change Q (P.equivRange.symm (P.equivRange y)) = Q y ∧ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · intro x y
    change ⟪J (L.orthogonalProjectionOnto x),J (L.orthogonalProjectionOnto y)⟫ +
      ⟪x - L.starProjection x,y - L.starProjection y⟫ = _
    rw [J.inner_map_map]
    change ⟪L.starProjection x,L.starProjection y⟫ + _ = _
    have a := (Submodule.mem_orthogonal L _).mp (L.sub_starProjection_mem_orthogonal y)
      _ (L.starProjection_apply_mem x)
    have b := (Submodule.mem_orthogonal L _).mp (L.sub_starProjection_mem_orthogonal x)
      _ (L.starProjection_apply_mem y)
    rw [real_inner_comm] at b
    rw [inner_sub_right] at a
    rw [inner_sub_left] at b
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    linarith only [a,b]
  · intro x
    change D x - (L.orthogonalProjectionOnto (D x)).val = D x
    rw [Z]; simp
  · intro x
    change J (L.orthogonalProjectionOnto (D x)) = 0
    rw [Z,map_zero]
  · intro x
    let y := P.equivRange.symm (L.orthogonalProjectionOnto x)
    have h : y.val.1 = L.starProjection x :=
      congrArg Subtype.val (P.equivRange.apply_symm_apply (L.orthogonalProjectionOnto x))
    change (x - (x - L.starProjection x),y.val.2) ∈ G
    rw [sub_sub_cancel,← h]
    exact y.2

end KacLandau.SDE.Driver
end

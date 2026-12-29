import KacLandau.HierarchyPatchFrame

/-! # Orthogonality and the moving weight

The normal equations imply Pythagoras in the physical weighted space
almost everywhere, even for an arbitrary representative of the local
limit. This controls the projected level by the original energy.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Bridge.Frame

variable {γ δ T t : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}
    (F : Frame γ δ T f a v n m) (b : Fin m → ℝ → ℝ)

theorem lp (ht : t ∈ Icc δ T) : MemLp (F.sol b t) 2 (law n (f t).prob) :=
  memLp_finsetSum _ (f := fun i x => b i t * (F.u i).test t x)
    fun i _ => ((F.u i).lp ht).const_mul _

theorem pair (ht : t ∈ Icc δ T) {w : Config n → ℝ}
    (lw : MemLp w 2 (law n (f t).prob)) :
    (∫ x, F.sol b t x * w x ∂law n (f t).prob) =
      ∑ i, b i t * ∫ x, (F.u i).test t x * w x ∂law n (f t).prob := by
  simp only [sol,Finset.sum_mul,mul_assoc,← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (((F.u i).lp ht).integrable_mul lw).const_mul _

theorem energy_eq (p : F.Projection b) (ht : t ∈ Icc δ T) :
    F.energy b t = normSq (f t).prob (F.sol b t) := by
  unfold normSq energy
  simp only [sq]
  rw [F.pair b ht (F.lp b ht)]
  refine Finset.sum_congr rfl fun i _ => congrArg (b i t * ·) ?_
  rw [← p.normal t ht i]
  simp only [mul_comm ((F.u i).test t _), F.pair b ht ((F.u i).lp ht)]
  apply Finset.sum_congr rfl
  intro j _
  change b j t * (F.u i).gram (F.u j) t = _
  rw [Window.gram_comm,Window.gram_eq]

theorem pair_eq (sp : Rows.Spatial f T v) :
    ∀ᵐ t ∂volume.restrict (Icc δ T),
      (∫ x, F.sol b t x * v n t x ∂law n (f t).prob) = F.energy b t := by
  have y : ∀ᵐ t ∂volume.restrict (Icc δ T), ∀ i,
      Trace.productPair v (F.u i).g t = F.Y i t :=
    ae_all_iff.mpr fun i => (F.trace i).representative
  filter_upwards [y,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left F.positive.le) (sp n)] with t hy ht it
  rw [F.pair b ht it,energy]
  refine Finset.sum_congr rfl fun i _ => congrArg (b i t * ·) ?_
  rw [← hy i,Trace.productPair,← PDF.prob_tensor,PDF.expect,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← mul_assoc,mul_comm _ ((F.u i).test t x),(F.u i).cancel ht]

theorem pythagoras (p : F.Projection b) (sp : Rows.Spatial f T v) :
    ∀ᵐ t ∂volume.restrict (Icc δ T),
      normSq (f t).prob (v n t - F.sol b t) + F.energy b t = levelEnergy f v n t := by
  filter_upwards [F.pair_eq b sp,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left F.positive.le) (sp n)] with t e ht it
  have j := F.lp b ht
  have d : normSq (f t).prob (v n t - F.sol b t) =
      levelEnergy f v n t - 2 * F.energy b t + normSq (f t).prob (F.sol b t) := by
    have ij : Integrable (fun x => 2 * (F.sol b t x * v n t x)) (law n (f t).prob) :=
      (j.integrable_mul it).const_mul 2
    rw [← e,levelEnergy,normSq,normSq,normSq,← integral_const_mul,
      ← integral_sub it.integrable_sq ij,
      ← integral_add (f := fun x => v n t x ^ 2 - 2 * (F.sol b t x * v n t x))
        (it.integrable_sq.sub ij) j.integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [d,← F.energy_eq b p ht]
  ring

theorem weight_eq (h : Regular f a) (ht : t ∈ Icc δ T) :
    (∑ i, b i t * (∑ j, b j t * F.weight t i j)) =
      weightVariation (f t) (a t) (F.sol b t) (F.sol b t) := by
  let D := tensorDot n (f t).val (a t)
  have j (i k) : Integrable (fun x => D x * ((F.u i).test t x * (F.u k).test t x)) := by
    obtain ⟨C,_,c⟩ := (F.u i).bound
    obtain ⟨A,_,d⟩ := (F.u k).bound
    refine (h.tensor (F.positive.trans_le ht.1) n).1.mul_bdd
      (((F.u i).meas t).mul ((F.u k).meas t)).aestronglyMeasurable (c := C*A) ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (c t ht x) (d t ht x) (abs_nonneg _) ((abs_nonneg _).trans (c _ ht x))
  let H (i k : Fin m) (x : Config n) :=
    b i t * (b k t * (D x * ((F.u i).test t x * (F.u k).test t x)))
  have k (i r) : Integrable (H i r) := ((j i r).const_mul _).const_mul _
  calc
    _ = ∑ i, ∑ r, ∫ x, H i r x := by
      simp only [H,weight,weightVariation,integral_const_mul,Finset.mul_sum,D]
    _ = ∫ x, ∑ i, ∑ r, H i r x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun r _ => k i r)]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun r _ => k i r).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [sol,Finset.sum_mul,Finset.mul_sum,H,D]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      ring

end KacLandau.Hierarchy.Bridge.Frame
end

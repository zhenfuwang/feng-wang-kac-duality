import KacLandau.MarginalIdentity

/-! # Ratios at zeros of the density

At a zero, the pair operator is nonnegative by the angular minimum
principle. Its integral in the partner variable is zero by the equation.
No strict positivity of the solution is required.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace KacLandau

theorem master_min {n : ℕ} (γ : ℝ) {φ : Config n → ℝ} {x : Config n}
    (d : ContDiff ℝ 2 φ) (b : ∀ y, φ x ≤ φ y) :
    0 ≤ landauMaster γ n φ x := by
  rw [← master_eq γ d]
  refine sum_nonneg fun l _ => div_nonneg (mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) ?_) (Nat.cast_nonneg _)
  have k := chain_twice l φ x d
  rw [angular,k.eq]
  refine ge_of_tendsto' (centered_lim k.first k.second k.cont) fun m =>
    div_nonneg ?_ (sq_nonneg _)
  simp only [orbit,hit,collide_zero]
  rw [sub_nonneg,two_mul]
  exact add_le_add (b _) (b _)

theorem raw_at_zero (γ : ℝ) (P : PDF Velocity) (d : Profile P.val) {v : Velocity}
    (h : P v = 0) (w : Velocity) : 0 ≤ raw γ P.val v w := by
  let x : Config 2 := ![v,w]
  have e : P.tensor 2 x = 0 := by simp [x,Fin.prod_univ_succ,h]
  have g := master_min γ (x := x) (d.tensor_smooth 2) (fun y =>
    e.le.trans ((P.tensor 2).nonneg y))
  rw [master_tensor P x γ d,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at g
  have a : rest P x 0 1 = 1 := by
    unfold rest
    rw [show ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ by decide,prod_empty]
  have b : rest P x 1 0 = 1 := by
    unfold rest
    rw [show ((univ : Finset (Fin 2)).erase 1).erase 0 = ∅ by decide,prod_empty]
  simp [a,b] at g
  change 0 ≤ (raw γ P.val v w + raw γ P.val w v) / (2 * 2) at g
  rw [raw_symm γ P.val w v] at g
  linarith

theorem Profile.raw_meas {P : PDF Velocity} (h : Profile P.val) (γ : ℝ) :
    Measurable (fun z : Velocity × Velocity => raw γ P.val z.1 z.2) := by
  have g i := (h.grad i).cont.measurable
  have k i j := (h.hess i j).cont.measurable
  unfold raw pairOp pairGrad pairHess contract dot
  fun_prop

variable {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem Reference.raw_zero (h : Reference γ f a) (ht : 0 < t) :
    ∀ᵐ z : Velocity × Velocity, f t z.1 = 0 → raw γ (f t).val z.1 z.2 = 0 := by
  have m : MeasurableSet {z : Velocity × Velocity |
      f t z.1 = 0 → raw γ (f t).val z.1 z.2 = 0} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((f t).meas.comp measurable_fst) measurable_const).compl.union
      (measurableSet_eq_fun ((h.profile ht).raw_meas γ) measurable_const)
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume) m).mpr
    (ae_of_all _ fun v => ?_)
  by_cases e : f t v = 0
  · have u := h.supp ht v
    rw [e,zero_mul] at u
    have g := (integral_eq_zero_iff_of_nonneg
      (fun w => raw_at_zero γ _ (h.profile ht) e w) ((h.spatial ht).raw_int v)).mp
      ((h.marginal ht v).trans u.symm)
    exact g.mono fun _ hy _ => hy
  exact ae_of_all _ fun _ u => (e u).elim

theorem Reference.support (h : Reference γ f a) (ht : 0 < t) :
    SupportedPair γ (f t) := by
  have u := h.raw_zero ht
  have v := (Measure.measurePreserving_swap (μ := (volume : Measure Velocity))
    (ν := volume)).quasiMeasurePreserving.ae u
  filter_upwards [u,v] with z hz gz
  unfold ratio
  by_cases b : f t z.1 * f t z.2 = 0
  · rw [b,zero_mul]
    rcases mul_eq_zero.mp b with c|c
    · exact (hz c).symm
    rw [raw_symm]
    exact (gz c).symm
  exact mul_div_cancel₀ _ b

end KacLandau
end

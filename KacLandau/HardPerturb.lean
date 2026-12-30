import KacLandau.HardScaleGaussian

/-! # Uniform pairing control for the energy correction

Adding a small mass of a dilate can fix the second moment. A further
Maxwellian component gives strict positivity. After both mixtures a fixed
fraction of the original product density remains. Consequently the same
choice of the two mixing weights works for all dilation and cutoff scales.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.HardScale

private theorem shared_mass {P Q : PDF (Config 2)} {r C : ℝ} (q : r ≤ 1)
    (h : ∀ x, r * P x ≤ Q x) {φ : Config 2 → ℝ}
    (a : Continuous φ) (w : ∀ x, ‖φ x‖ ≤ C) :
    |(∫ x, φ x ∂Q.prob) - ∫ x, φ x ∂P.prob| ≤ 2 * (1 - r) * C := by
  let B := fun x => Q x - r * P x + (1 - r) * P x
  have b (x) : |Q x - P x| ≤ B x := by
    have j := mul_nonneg (sub_nonneg.mpr q) (P.nonneg x)
    unfold B
    exact abs_le.mpr ⟨by linarith [h x],by linarith⟩
  have i : Integrable B := (Q.int.sub (P.int.const_mul r)).add (P.int.const_mul _)
  have m : (∫ x, B x) = 2 * (1 - r) := by
    unfold B
    erw [integral_add (Q.int.sub (P.int.const_mul r)) (P.int.const_mul (1-r))]
    simp only [Pi.sub_apply]
    rw [integral_sub Q.int (P.int.const_mul r),integral_const_mul,integral_const_mul,P.mass,Q.mass]
    ring
  rw [PDF.expect,PDF.expect,← integral_sub
    (Q.int.mul_bdd a.aestronglyMeasurable (ae_of_all _ w))
    (P.int.mul_bdd a.aestronglyMeasurable (ae_of_all _ w)),← Real.norm_eq_abs,← m,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const C) (ae_of_all _ fun x => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs (Q x - P x)]
  exact mul_le_mul (b x) (w x) (norm_nonneg _) ((abs_nonneg _).trans (b x))

private theorem retained {δ : ℝ} (d : δ ∈ Icc (0:ℝ) 1) (P Q R : PDF Velocity)
    (x : Config 2) :
    (1 - δ)^4 * P.tensor 2 x ≤ (mix d (mix d P Q) R).tensor 2 x := by
  have u := sub_nonneg.mpr d.2
  have low (v) : (1 - δ)^2 * P v ≤ mix d (mix d P Q) R v := by
    rw [sq,mul_assoc,mix_apply,mix_apply]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg d.1 (Q.nonneg _))) u)
      (mul_nonneg d.1 (R.nonneg _))
  rw [PDF.tensor_apply,PDF.tensor_apply,Fin.prod_univ_two,Fin.prod_univ_two]
  refine le_trans (le_of_eq ?_) (mul_le_mul (low (x 0)) (low (x 1))
    (mul_nonneg (sq_nonneg _) (P.nonneg _)) ((mix _ _ _).nonneg _))
  ring

/-- The mass estimate is uniform even when the two added laws are chosen
after the weight, with no bound on their moments or densities. -/
theorem adjust_uniform (P : PDF Velocity) {φ : Config 2 → ℝ}
    (a : Continuous φ) (k : HasCompactSupport φ) {η : ℝ} (u : 0 < η) :
    ∃ (δ : ℝ) (d : δ ∈ Icc (0:ℝ) 1), 0 < δ ∧ ∀ Q R : PDF Velocity,
      |(∫ x, φ x ∂((mix d (mix d P Q) R).tensor 2).prob) -
        ∫ x, φ x ∂(P.tensor 2).prob| < η := by
  obtain ⟨C,w⟩ := k.exists_bound_of_continuous a
  have c : Tendsto (fun j => 2 * (1 - (1 - shrink j)^4) * C) atTop (𝓝 0) := by
    simpa using (((((shrink_lim.const_sub 1).pow 4).const_sub 1).const_mul 2).mul_const C)
  obtain ⟨j,hj⟩ := (c.eventually (gt_mem_nhds u)).exists
  have d : shrink j ∈ Icc (0:ℝ) 1 := ⟨(shrink_pos j).le,shrink_le j⟩
  refine ⟨shrink j,d,shrink_pos j,?_⟩
  intro Q R
  exact (shared_mass (pow_le_one₀ (sub_nonneg.mpr d.2) (sub_le_self _ d.1))
    (retained d P Q R) a w).trans_lt hj

end KacLandau.HardScale
end

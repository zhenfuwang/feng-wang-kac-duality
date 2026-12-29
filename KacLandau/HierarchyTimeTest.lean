import KacLandau.HierarchyAdjointLimit

/-! # Bounded measurable time cutoffs of spatial tests -/

noncomputable section
open MeasureTheory
namespace KacLandau.Hierarchy.Rows
variable {R : ℕ} {φ : Config R → ℝ} {η : ℝ → ℝ} {B : ℝ}

theorem SmoothTest.separable (d : CbTwo φ) (m : Measurable η) (b : ∀ t, |η t| ≤ B) :
    SmoothTest (fun t x => η t * φ x) := by
  have s := SmoothTest.fixed d
  have y : Measurable (fun z : ℝ × Config R => η (posTime z.1)) :=
    m.comp (measurable_subtype_coe.comp (posTime_meas.comp measurable_fst))
  have h (t) : fderiv ℝ (fun x => η t * φ x) = fun x => η t • fderiv ℝ φ x :=
    funext fun x => fderiv_const_mul (d.smooth.differentiable (by decide) x) _
  have k (t x) : fderiv ℝ (fderiv ℝ (fun x => η t * φ x)) x =
      η t • fderiv ℝ (fderiv ℝ φ) x := by
    rw [h,fderiv_fun_const_smul
      ((d.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x)]
  have pos := (abs_nonneg _).trans (b 0)
  obtain ⟨A,a⟩ := s.bounded
  obtain ⟨C,c⟩ := d.first
  obtain ⟨D,e⟩ := d.second
  refine ⟨y.mul (d.smooth.continuous.measurable.comp measurable_snd),fun _ _ => contDiff_const.mul d.smooth,
    ⟨B*A,?_⟩,⟨B*C,?_⟩,⟨B*D,?_⟩,?_,?_⟩
  · intro t ht x
    rw [abs_mul]
    exact mul_le_mul (b t) (a t ht x) (abs_nonneg _) pos
  · intro t _ x
    rw [h,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (b t) (c x) (norm_nonneg _) pos
  · intro t _ x
    rw [k]
    let D := fderiv ℝ (fderiv ℝ φ) x
    have ep := (norm_nonneg D).trans (e x)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg pos ep) fun z => ?_
    rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (b t) ((D.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (e x) (norm_nonneg _))) (norm_nonneg _) pos
  · intro i j l
    have z := s.grad i j l
    unfold Joint at *
    simp only [relGrad,h,_root_.smul_apply,smul_eq_mul]
    exact y.mul z
  intro i j l r
  have z := s.hess i j l r
  unfold Joint at *
  simp only [relHess,k,_root_.smul_apply,smul_eq_mul]
  exact y.mul z

end KacLandau.Hierarchy.Rows
end

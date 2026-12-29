import KacLandau.HierarchyAdjoint

/-! # Bounded time-dependent spatial tests with two derivatives -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.Hierarchy.Rows
variable {R : ℕ} {U : ℝ → Config R → ℝ} {i j : Fin R}

structure SmoothTest (U : ℝ → Config R → ℝ) : Prop where
  meas : Joint U
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (U t)
  bounded : ∃ C, ∀ t, 0 < t → ∀ x, |U t x| ≤ C
  first : ∃ C, ∀ t, 0 < t → ∀ x, ‖fderiv ℝ (U t) x‖ ≤ C
  second : ∃ C, ∀ t, 0 < t → ∀ x, ‖fderiv ℝ (fderiv ℝ (U t)) x‖ ≤ C
  grad : ∀ i j k, Joint (fun t x => relGrad i j (U t) x k)
  hess : ∀ i j k l, Joint (fun t x => relHess i j (U t) x k l)

theorem SmoothTest.fixed {φ : Config R → ℝ} (h : CbTwo φ) : SmoothTest (fun _ => φ) := by
  obtain ⟨A,b⟩ := h.bounded
  obtain ⟨B,c⟩ := h.first
  obtain ⟨D,e⟩ := h.second
  have r := h.smooth.continuous_fderiv (by decide)
  have s := (h.smooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  exact ⟨h.smooth.continuous.measurable.comp measurable_snd, fun _ _ => h.smooth,
    ⟨A,fun _ _ x => (Real.norm_eq_abs _).symm.le.trans (b x)⟩,⟨B,fun _ _ => c⟩,⟨D,fun _ _ => e⟩,
    fun _ _ _ => (r.clm_apply continuous_const).measurable.comp measurable_snd,
    fun _ _ _ _ => ((s.clm_apply continuous_const).clm_apply continuous_const).measurable.comp
      measurable_snd⟩

theorem swap_bound (x : Config R) (i j : Fin R) :
    ‖x - x ∘ Equiv.swap i j‖ ≤ ‖x i - x j‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  by_cases hi : k = i
  · simp [hi]
  by_cases hj : k = j
  · simp [hj,norm_sub_rev]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem SmoothTest.first_bound (h : SmoothTest U) (i j : Fin R) (k : Axis) (c : ℝ) :
    ∃ A B, 0 ≤ A ∧ (∀ t, 0 < t → ∀ x, |c * relGrad i j (U t) x k| ≤ A) ∧
      EdgeLip i j (fun t x => c * relGrad i j (U t) x k) B := by
  obtain ⟨A,a⟩ := h.first
  obtain ⟨B,b⟩ := h.second
  have l : 0 ≤ A := le_trans (norm_nonneg (fderiv ℝ (U 1) 0)) (a 1 zero_lt_one 0)
  have r : 0 ≤ B := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (U 1)) 0)) (b 1 zero_lt_one 0)
  let u := kick i j (basis k)
  have e : ‖u‖ ≤ 1 := (kick_norm i j (basis k)).trans (norm_basis k).le
  refine ⟨|c| * A,|c| * B,mul_nonneg (abs_nonneg _) l,?_,?_⟩
  · intro t ht x
    rw [abs_mul,← Real.norm_eq_abs (relGrad _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (U t) x).le_opNorm u).trans
      ((mul_le_of_le_one_right (norm_nonneg _) e).trans (a t ht x))) (abs_nonneg _)
  intro t ht x
  let D := fderiv ℝ (U t)
  let y := x ∘ Equiv.swap i j
  have g : ‖D x - D y‖ ≤ B * ‖x - y‖ := (convex_univ : Convex ℝ (Set.univ : Set (Config R))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((h.smooth t ht).fderiv_right (m := 1) (by norm_num)).differentiable (by decide) z)
    (fun z _ => b t ht z) (mem_univ y) (mem_univ x)
  rw [← mul_sub,abs_mul,mul_assoc,← Real.norm_eq_abs (_ - _)]
  exact mul_le_mul_of_nonneg_left (((D x - D y).le_opNorm u).trans
    ((mul_le_of_le_one_right (norm_nonneg _) e).trans
      (g.trans (mul_le_mul_of_nonneg_left (swap_bound x i j) r)))) (abs_nonneg _)

theorem SmoothTest.second_bound (h : SmoothTest U) (i j : Fin R) (k l : Axis) :
    ∃ C, ∀ t, 0 < t → ∀ x, |relHess i j (U t) x k l| ≤ C := by
  obtain ⟨C,e⟩ := h.second
  refine ⟨C,fun t ht x => ?_⟩
  let D := fderiv ℝ (fderiv ℝ (U t)) x
  have q (r) : ‖kick i j (basis r)‖ ≤ 1 := (kick_norm _ _ _).trans (norm_basis r).le
  let u := kick i j (basis k)
  rw [← Real.norm_eq_abs]
  exact ((D u).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (q l)).trans
    ((D.le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) (q k)).trans (e t ht x))))

end KacLandau.Hierarchy.Rows
end

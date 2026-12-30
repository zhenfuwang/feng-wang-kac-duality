import KacLandau.JointFisherTensor

/-! # Weighted Fisher information and moments for smooth compact data

Nonnegativity and the uniform bound on second derivatives imply a
pointwise bound on the square of each first derivative by a multiple
of the density. This allows vacuum without assuming a smooth square root.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

variable {P : PDF Velocity}

theorem compact_moments (d : ContDiff ℝ ∞ P.val) (s : HasCompactSupport P.val) (m : ℝ) :
    Integrable (fun x => P x * size x ^ m) :=
  (d.continuous.mul (size_cont.rpow_const fun x => Or.inl (size_pos x).ne'))
    |>.integrable_of_hasCompactSupport s.mul_right

private theorem compact_direction (d : ContDiff ℝ ∞ P.val) (s : HasCompactSupport P.val)
    (i : Axis) : ∃ M > 0, ∀ x, (dx i P.val x)^2 ≤ M * P x := by
  have g : ContDiff ℝ ∞ (dx i P.val) :=
    (d.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have k : HasCompactSupport (dx i P.val) := s.fderiv_apply ℝ (basis i)
  obtain ⟨B,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous (g.continuous_fderiv (by simp))
  let C := B + 1
  have c : 0 < C := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (b 0)) zero_lt_one
  have h (y) : ‖fderiv ℝ (dx i P.val) y‖ ≤ C :=
    (b y).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨4*C,by positivity,fun x => ?_⟩
  let a := -(dx i P.val x) / (2*C)
  let v := a • basis i
  let f (t : ℝ) := P (x + t • v)
  have q (t : ℝ) : HasDerivAt f (a * dx i P.val (x+t • v)) t := by
    have u : HasDerivAt (fun r : ℝ => x+r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have z := (d.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t u
    rwa [show fderiv ℝ P.val (x+t • v) v = a * dx i P.val (x+t • v)
      from map_smul (fderiv ℝ P.val (x+t • v)) a (basis i)] at z
  obtain ⟨t,l,e⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one
    (show Continuous f from continuous_iff_continuousAt.mpr fun t => (q t).continuousAt).continuousOn (fun t _ => q t)
  simp only [f,one_smul,zero_smul,add_zero,sub_zero,div_one] at e
  have z := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => g.differentiable (by simp) y) (fun y _ => h y)
    (convex_univ (𝕜 := ℝ)) (mem_univ x) (mem_univ (x+t • v))
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg l.1.le] at z
  have w : ‖v‖ = |a| := by simp [v,norm_smul]
  have u := z.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) l.2.le) c.le)
  rw [w,Real.norm_eq_abs] at u
  have o : a * (dx i P.val (x+t • v) - dx i P.val x) ≤ C * a^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans_eq
      (by rw [mul_left_comm,← sq,sq_abs])
  have y : 0 ≤ P x + a * dx i P.val x + C * a^2 := by
    linarith only [o,e,P.nonneg (x+v)]
  unfold a at y
  field_simp at y
  linarith only [y]

theorem compact_fisher (d : ContDiff ℝ ∞ P.val) (s : HasCompactSupport P.val)
    (γ : ℝ) : FiniteFisher γ P := by
  let p (x : Velocity) (i : Axis) := dx i P.val x / P x
  have c (i) : Continuous (dx i P.val) :=
    (d.continuous_fderiv (by simp)).clm_apply continuous_const
  have m (i) : Measurable (fun x => p x i) := (c i).measurable.div P.meas
  refine ⟨p,m,?_,?_⟩
  · intro i φ e l
    have r (v) : P v * p v i = dx i P.val v := by
      by_cases hv : P v = 0
      · have a : IsLocalMin P.val v := Eventually.of_forall fun y => hv.le.trans (P.nonneg y)
        simp [hv,dx,dir,a.fderiv_eq_zero]
      exact mul_div_cancel₀ _ hv
    simp_rw [r]
    have g : Continuous (dx i φ) :=
      (e.continuous_fderiv (by decide)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((c i).mul e.continuous).integrable_of_hasCompactSupport l.mul_left)
      ((d.continuous.mul g).integrable_of_hasCompactSupport (l.fderiv_apply ℝ (basis i)).mul_left)
      ((d.continuous.mul e.continuous).integrable_of_hasCompactSupport l.mul_left)
      (fun x _ => d.differentiable (by simp) x) (fun x _ => e.differentiable (by decide) x)
  rw [PDF.expect_int]
  have j (i : Axis) : Integrable (fun v => P v * (br (fisherOrder γ) v * p v i ^ 2)) := by
    obtain ⟨M,b,h⟩ := compact_direction d s i
    have u : Continuous (fun v => br (fisherOrder γ) v * M) := (br_cont _).mul continuous_const
    have l := (u.continuousOn.integrableOn_compact (μ := volume) s.isCompact).integrable_indicator (isClosed_tsupport P.val).measurableSet
    refine l.mono' (P.meas.mul ((br_cont _).measurable.mul
      ((m i).pow_const 2))).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (P.nonneg _) (mul_nonneg (br_pos _ _).le (sq_nonneg _)))]
    by_cases a : v ∈ tsupport P.val
    · rw [indicator_of_mem a,mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (br_pos _ _).le
      unfold p
      rcases (P.nonneg v).eq_or_lt with e|e
      · simpa [e.symm] using b.le
      rw [div_pow,sq (P v),mul_div_assoc',mul_div_mul_left _ _ e.ne']
      exact (div_le_iff₀ e).mpr (h v)
    rw [indicator_of_notMem a,image_eq_zero_of_notMem_tsupport a,zero_mul]
  simp only [vecSq,Finset.mul_sum]
  exact integrable_finsetSum Finset.univ fun i _ => j i

end KacLandau.Appendix.Printed
end

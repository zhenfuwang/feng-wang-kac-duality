import KacLandau.SDEContinuityAlgebra

/-! # Integrated fourth-moment identity from the path-space equations -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T s t : ℝ}

def quartic (γ : ℝ) (f : Config n → ℝ) (x : Config n) (y : ℝ) :=
  (f x - y)^2 * (6 * generator γ n (fun z => f z^2) x -
    (8*f x + 4*y) * generator γ n f x)

theorem PathSolution.fourth_identity (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 ≤ s) (l : s ≤ t) (v : Test (Config n))
    (d : ContDiff ℝ 2 v.val) (k : HasCompactSupport v.val) :
    (∫ q, ‖v (eval t q) - v (eval s q)‖^4 ∂(Q : Measure (Trajectory n))) =
      ∫ u in Ioc s t, ∫ q, quartic γ v.val (eval u q) (v (eval s q))
        ∂(Q : Measure (Trajectory n)) := by
  let μ := (Q : Measure (Trajectory n))
  let X (t : ℝ) (q : Trajectory n) := v (eval t q)
  let w (m : ℕ) : Test (Trajectory n) :=
    ⟨fun q => X s q ^ m,((d.continuous.comp (eval_cont s)).pow m).measurable,
      fun _ => ⟨pow_nonneg (v.nonneg _) _,pow_le_one₀ (v.nonneg _) (v.le_one _)⟩⟩
  let Y (m j : ℕ) (q : Trajectory n) := (X t q^m - X s q^m) * X s q^j
  let Z (m j : ℕ) (u : ℝ) (q : Trajectory n) :=
    generator γ n (fun z => v z^m) (eval u q) * X s q^j
  let A (m j : ℕ) (u : ℝ) := ∫ q, Z m j u q ∂μ
  have iy (m j : ℕ) : Integrable (Y m j) μ := by
    have i (u : ℝ) : Integrable (fun q => X u q^m) μ :=
      (integrable_const (1:ℝ)).mono' ((d.continuous.comp (eval_cont u)).pow m).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_of_nonneg (pow_nonneg (v.nonneg _) _)]
          exact pow_le_one₀ (v.nonneg _) (v.le_one _))
    exact (w j).mul ((i t).sub (i s))
  have c (m : ℕ) : HasCompactSupport (fun x => v x ^ (m+1)) := by
    simp_rw [pow_succ]
    exact k.mul_left
  have iz (m j : ℕ) (u : ℝ) : Integrable (Z (m+1) j u) μ := by
    obtain ⟨e⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (ae_of_all _ (a.cap u))
    exact (w j).mul ((a.law u).integrable_comp_of_integrable
      (e.expect_int (generator_int (by linarith) hi (d.pow _) (c m))))
  have pair (m j : ℕ) : IntegrableOn (A (m+1) j) (Ioc s t) ∧
      (∫ q, Y (m+1) j q ∂μ) = ∫ u in Ioc s t, A (m+1) j u := by
    have z := a.martingale b h lo hi s t p l (w j)
      ((d.continuous.comp (eval_cont s)).pow j)
      (fun x y e => congrArg (fun r => v r ^ j) (e s le_rfl))
      _ (d.pow _) (c m)
    exact ⟨((z.1.mono (show Icc s t ⊆ Ici s from Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self,z.2⟩
  have iy1 := iy 4 0
  have iy2 := (iy 3 1).const_mul (4:ℝ)
  have iy3 := (iy 2 2).const_mul (6:ℝ)
  have iy4 := (iy 1 3).const_mul (4:ℝ)
  have ia1 := (pair 3 0).1
  have ia2 := (pair 2 1).1.const_mul (4:ℝ)
  have ia3 := (pair 1 2).1.const_mul (6:ℝ)
  have ia4 := (pair 0 3).1.const_mul (4:ℝ)
  have e (q : Trajectory n) : ‖v (eval t q) - v (eval s q)‖^4 =
      Y 4 0 q - 4 * Y 3 1 q + 6 * Y 2 2 q - 4 * Y 1 3 q := by
    simp only [Y,X,Real.norm_eq_abs]
    rcases le_total (v (eval t q)) (v (eval s q)) with z|z
    · rw [abs_of_nonpos (sub_nonpos.mpr z)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr z)]; ring
  simp_rw [e]
  erw [integral_sub ((iy1.sub' iy2).add iy3) iy4,integral_add (iy1.sub' iy2) iy3,
    integral_sub iy1 iy2,integral_const_mul,integral_const_mul,integral_const_mul,
    (pair 3 0).2,(pair 2 1).2,(pair 1 2).2,(pair 0 3).2]
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ia1 ia2,← integral_add (ia1.sub ia2) ia3,
    ← integral_sub ((ia1.sub ia2).add ia3) ia4]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have i1 := iz 3 0 u
  have i2 := (iz 2 1 u).const_mul (4:ℝ)
  have i3 := (iz 1 2 u).const_mul (6:ℝ)
  have i4 := (iz 0 3 u).const_mul (4:ℝ)
  simp only [Pi.sub_apply,Pi.add_apply,A]
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub i1 i2,← integral_add (i1.sub i2) i3,← integral_sub ((i1.sub i2).add i3) i4]
  exact integral_congr_ae (ae_of_all _ fun q => by
    simpa only [Pi.sub_apply,Pi.add_apply,Z,X,pow_zero,mul_one,quartic] using
      quartic_generator γ (eval u q) d (v (eval s q)))

end KacLandau.SDE.Approx
end

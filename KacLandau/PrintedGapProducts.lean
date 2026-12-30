import KacLandau.PrintedGapIdentity

/-! # Two-particle factorization of the score error -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed.Gap

open MaxwellMolecules JointFisher

variable {R B : Velocity → ℝ}

private theorem one_pair {f g : Velocity → ℝ} (i : Integrable f) (j : Integrable g) :
    Integrable (fun x : Plane => f (x 0) * g (x 1)) ∧
      (∫ x : Plane, f (x 0) * g (x 1)) = (∫ v, f v) * (∫ v, g v) := by
  have a : Integrable (fun x : Plane => ∏ t, ![f,g] t (x t)) := by
    apply Integrable.fintype_prod (μ := fun _ => volume)
    intro u
    fin_cases u
    · exact i
    exact j
  have b := integral_fintype_prod_eq_prod (μ := fun _ => volume) ![f,g]
  simp only [Fin.prod_univ_two] at a b
  exact ⟨a,b⟩

private theorem pair (r : Fin 2) {f g : Velocity → ℝ} (i : Integrable f) (j : Integrable g) :
    Integrable (fun x : Plane => f (x r) * g (x (other r))) ∧
      (∫ x : Plane, f (x r) * g (x (other r))) = (∫ v, f v) * (∫ v, g v) := by
  fin_cases r
  · exact one_pair i j
  simp_rw [mul_comm (f _),mul_comm (∫ v, f v)]
  exact one_pair j i

private theorem on_prod (d : ContDiff ℝ ∞ R) (x : Plane) (r : Index 2) :
    fderiv ℝ (prod R) x (unit r) = dx r.2 R (x r.1) * R (x (other r.1)) := by
  let F (i : Fin 2) := R ∘ (ContinuousLinearMap.proj i : Plane →L[ℝ] Velocity)
  have u (i : Fin 2) := (d.differentiable (by simp) (x i)).hasFDerivAt.comp x
    (ContinuousLinearMap.proj i : Plane →L[ℝ] Velocity).hasFDerivAt
  have y : prod R = fun v => F 0 v * F 1 v := rfl
  rw [y,fderiv_fun_mul (u 0).differentiableAt (u 1).differentiableAt,(u 0).fderiv,(u 1).fderiv]
  rcases r with ⟨i,j⟩
  fin_cases i <;> simp [unit,dx,dir,other,mul_comm]

theorem gap_on_prod (d : ContDiff ℝ ∞ R) (n : ∀ x, 0 < R x)
    {w : Field 2} {p : Velocity → ℝ} {K ε : ℝ} (e : w.val = base p K ε)
    (r : Index 2) (x : Plane) :
    prod R x * (fderiv ℝ (prod R) x (unit r) / prod R x + coord r (w.val x))^2 ≤
      2 * ((R (x r.1) * (dx r.2 R (x r.1) / R (x r.1) - score p ε r.2 (x r.1))^2) *
        R (x (other r.1))) +
      2 * ((R (x r.1) * score p ε r.2 (x r.1)^2) *
        (R (x (other r.1)) * (1 - mask K ε (x (other r.1)))^2)) := by
  have f (i : Fin 2) : prod R x = R (x i) * R (x (other i)) := by
    fin_cases i
    · rfl
    exact mul_comm _ _
  rw [on_prod d x r,f r.1,mul_div_mul_right _ _ (n _).ne',e]
  change _ * (dx r.2 R (x r.1) / R (x r.1) +
      -(score p ε r.2 (x r.1) * mask K ε (x (other r.1))))^2 ≤ _
  have k := mul_nonneg (n (x r.1)).le (n (x (other r.1))).le
  generalize R (x r.1) = a, R (x (other r.1)) = b,
    dx r.2 R (x r.1) = u, score p ε r.2 (x r.1) = v, mask K ε (x (other r.1)) = m at k ⊢
  linarith only [mul_nonneg k (sq_nonneg (u/a-v-v*(1-m)))]

theorem error_mass {U V : Axis → Velocity → ℝ} (r : Index 2) (i : Integrable R)
    (j : Integrable B) (u : Integrable (U r.2)) (v : Integrable (V r.2)) :
    let G (x : Plane) := 2 * (U r.2 (x r.1) * R (x (other r.1))) +
      2 * (V r.2 (x r.1) * B (x (other r.1)))
    Integrable G ∧ (∫ x, G x) =
      2 * ((∫ x, U r.2 x) * ∫ x, R x) + 2 * ((∫ x, V r.2 x) * ∫ x, B x) := by
  obtain ⟨a,b⟩ := pair r.1 u i
  obtain ⟨c,w⟩ := pair r.1 v j
  refine ⟨(a.const_mul _).fun_add (c.const_mul _),?_⟩
  dsimp only
  rw [integral_add (a.const_mul _) (c.const_mul _),integral_const_mul,integral_const_mul,b,w]

end KacLandau.Appendix.Printed.Gap
end

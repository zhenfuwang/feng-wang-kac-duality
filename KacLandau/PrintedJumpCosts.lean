import KacLandau.PrintedJumpSpace
import KacLandau.PrintedJumpOperator

/-! # Uniform integral bounds for the compact observables -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard

def Budget (M D : ℝ) (φ : ℝ → Config 2 → ℝ) :=
  ∀ h ∈ Ioc (0:ℝ) (1/8), ∀ G : Config 2 → ℝ, (∀ x, G x ∈ Icc 0 M) →
    |∫ x, G x * φ h x| ≤ D ∧
      |∫ x, G x * laplacian (φ h) x| ≤ D/h^2

variable {M : ℝ} {f : Config 2 → ℝ} {κ : ℝ → ℝ}

theorem stripProbe_budget (m : 0 < M) (d : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    {a : ℝ} (u : a ∈ Icc (0:ℝ) 3) :
    ∃ D > 0, Budget M D (stripProbe f a) := by
  obtain ⟨B,R,y,_,e⟩ := stripProbe_bound d k
  let K := 24 * volume.real (shell 2 R)
  have z : 0 ≤ K := mul_nonneg (by norm_num) measureReal_nonneg
  refine ⟨M*B*K+1,by positivity,?_⟩
  intro h hh G g
  have p := hh.1
  have v := e a u h ⟨p,hh.2.trans (by norm_num)⟩
  have l (x) : |G x| ≤ M := by rw [abs_of_nonneg (g x).1]; exact (g x).2
  constructor
  · refine (strip_integral_bound (R := R) (K := M * (B/h)) p hh.2 (fun x => ?_)
      (fun x hx => by rw [((v x).2.2 hx).1,mul_zero])).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (l _) (v x).1 (abs_nonneg _) m.le
    change M * (B/h) * (K*h) ≤ _
    rw [show M * (B/h) * (K*h) = M*B*K by field_simp]
    linarith
  refine (strip_integral_bound (R := R) (K := M * (B/h^3)) p hh.2 (fun x => ?_)
    (fun x hx => by rw [((v x).2.2 hx).2,mul_zero])).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (l _) (v x).2.1 (abs_nonneg _) m.le
  change M * (B/h^3) * (K*h) ≤ _
  rw [show M * (B/h^3) * (K*h) = M*B*K / h^2 by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem inside_budget (m : 0 < M) (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ) :
    ∃ D > 0, Budget M D (inside κ) := by
  let f := quad κ (fun r => 2*r)
  have e : inside κ = stripProbe f 3 := by
    funext h x
    unfold inside stripProbe f quad innerRamp
    ring
  rw [e]
  exact stripProbe_budget m (quad_smooth d (by fun_prop)) (quad_compact k _)
    ⟨by norm_num,le_rfl⟩

theorem outer_budget (m : 0 < M) (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ) :
    ∃ D > 0, Budget M D (outerPrimitive κ) := by
  let f := quad κ (fun r => inverseMode r * (2*r))
  have e : outerPrimitive κ = stripProbe f 0 := by
    funext h x
    unfold outerPrimitive stripProbe f quad outerRamp
    rw [add_zero]
    ring
  rw [e]
  exact stripProbe_budget m (quad_smooth d (inverseMode_smooth.mul (by fun_prop))) (quad_compact k _)
    ⟨le_rfl,by norm_num⟩

end KacLandau.Appendix.Printed
end

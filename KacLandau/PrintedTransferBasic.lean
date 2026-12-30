import KacLandau.PrintedLossBasic

/-! # Physical scaling of the classical solution for the two-step profile -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier HardScale

variable {ε b T : ℝ} {φ : Plane → ℝ} {F : Path}

private theorem rescaled_distance (e : 0 < ε) (l : Label 2) (x : Plane) :
    ‖rel l (ε • x)‖ / ε = ‖rel l x‖ ∧
      ‖rel l (ε • x)‖ ^ (-3:ℝ) = (ε ^ 3)⁻¹ * ‖rel l x‖ ^ (-3:ℝ) := by
  have a : ‖rel l (ε • x)‖ = ε * ‖rel l x‖ := by
    simp only [rel, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg e.le]
  rw [a,mul_div_cancel_left₀ _ e.ne',
    Real.rpow_neg (mul_nonneg e.le (norm_nonneg _)),Real.rpow_neg (norm_nonneg _),
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,mul_pow,
    mul_inv]
  exact ⟨rfl,rfl⟩

theorem rescaled_generator (e : 0 < b) (d : ContDiff ℝ 2 φ) (x : Plane) :
    regularized (-3) ((b^6)^2) (resCut b) 2 (fun y => φ (b^6 • y)) x =
      (b^6)^3 * regularized (-3) (b^6) (step b) 2 φ (b^6 • x) := by
  have a : ContDiff ℝ 2 (fun y => φ (b^6 • y)) := d.comp (contDiff_id.const_smul _)
  rw [resCut_eq e,op,regularized_angular _ _ _ a, regularized_angular _ _ _ d,
    one_mul,add_sub_cancel_right,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro l _
    have z := rescaled_distance (pow_pos e 6) l x
    rw [z.2,z.1,div_one,angular_scale]
    field_simp
  rw [laplacian_scale d]
  ring

def zoom (ε : ℝ) (F : Path) (t : ℝ) (x : Plane) := ε^6 * F (ε^3*t) (ε • x)

theorem zoom_classical (e : 0 < b) (f : Flow (-3) (b^6) (step b) F) (T : ℝ) :
    ClassicalSolution (-3) ((b^6)^2) (resCut b) T (zoom (b^6) F) := by
  let r := b^6
  have p : 0 < r := pow_pos e 6
  have q := pow_pos p 3
  have g := f.classical (r^3 * T)
  have h (s) (a : s ∈ Icc 0 T) : r^3 * s ∈ Icc 0 (r^3 * T) :=
    ⟨mul_nonneg q.le a.1,mul_le_mul_of_nonneg_left a.2 q.le⟩
  have k (s) (a : s ∈ Ioc 0 T) : r^3 * s ∈ Ioc 0 (r^3 * T) :=
    ⟨mul_pos q a.1,mul_le_mul_of_nonneg_left a.2 q.le⟩
  have v (s) (a : s ∈ Ioc 0 T) : ContDiff ℝ 2 (fun x => F (r^3*s) (r • x)) :=
    (g.smooth _ (k s a)).comp (contDiff_id.const_smul _)
  obtain ⟨M,w⟩ := g.bounded
  refine mul_solution (F := fun t x => F (r^3*t) (r • x))
    ⟨?_,⟨M,fun t ht x => w _ (h t ht) _⟩,v,?_⟩ (r^6)
  · exact g.cont.comp' (f := fun y : ℝ × Plane => (r^3*y.1,r • y.2)) (by fun_prop)
      (fun _ a => ⟨h _ a.1,mem_univ _⟩)
  intro s a x
  have j := g.equation _ (k s a) (r • x)
  change HasDerivAt (fun t => F (r^3*t) (r • x))
    (regularized (-3) ((b^6)^2) (resCut b) 2 (fun y => F (r^3*s) (b^6 • y)) x) s
  rw [rescaled_generator e (g.smooth _ (k s a)),mul_comm]
  have m := j.comp s ((hasDerivAt_id' s).const_mul (r^3))
  rw [mul_one] at m
  exact m

end KacLandau.Appendix.Printed
end

import KacLandau.PrintedLowerBound
import KacLandau.PrintedPacket

/-! # A quantitative lower bound through one-particle tail integrals -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open JointFisher MaxwellMolecules

private def pair (f g : Velocity → ℝ) (x : Config 2) := f (x 0) * g (x 1)

private theorem pair_prod (f g : Velocity → ℝ) :
    pair f g = fun x : Config 2 => ∏ i, ![f,g] i (x i) := by
  funext x
  rw [Fin.prod_univ_two]
  rfl

private theorem pair_int {f g : Velocity → ℝ} (i : Integrable f) (j : Integrable g) :
    Integrable (pair f g) := by
  rw [pair_prod]
  apply Integrable.fintype_prod (μ := fun _ => volume)
  intro t
  fin_cases t
  · exact i
  exact j

private theorem pair_mass (f g : Velocity → ℝ) :
    (∫ x, pair f g x) = (∫ v, f v) * (∫ v, g v) := by
  rw [pair_prod,volume_pi,integral_fintype_prod_eq_prod ![f,g],Fin.prod_univ_two]
  rfl

theorem raw_prod_int {f : Velocity → ℝ} (i : Integrable f) : Integrable (prod f) :=
  pair_int i i

theorem raw_prod_mass (f : Velocity → ℝ) : (∫ x, prod f x) = (∫ v, f v)^2 := by
  rw [sq]
  exact pair_mass _ _

variable {ε D : ℝ} {f g : Velocity → ℝ}

private theorem core_test (e : 0 ≤ ε) (n : ∀ v, 0 ≤ f v) (z : ∀ v, 0 ≤ g v)
    (away : ∀ v, 2 ≤ ε * ‖v‖ → f v ≤ g v)
    (p : 0 < D) (w : ∀ r, 4 - D ≤ weight r) (x : Config 2) :
    4 * pair f f x - D * (pair g f x + pair f g x) ≤
      pair f f x * weight (ε^2 * energy x) := by
  have l : 0 ≤ pair f f x := mul_nonneg (n _) (n _)
  have j : 0 ≤ pair g f x := mul_nonneg (z _) (n _)
  have k : 0 ≤ pair f g x := mul_nonneg (n _) (z _)
  by_cases h : ε^2 * energy x ≤ 8
  · have a := weight_core (r := ε^2 * energy x)
      ⟨mul_nonneg (sq_nonneg _) (energy_nn _),h⟩
    linarith only [mul_nonneg p.le (add_nonneg j k),mul_le_mul_of_nonneg_left a l]
  have b : pair f f x ≤ pair g f x + pair f g x := by
    by_cases y : 2 ≤ ε * ‖x 0‖
    · exact (mul_le_mul_of_nonneg_right (away _ y) (n _)).trans (le_add_of_nonneg_right k)
    have y' : 2 ≤ ε * ‖x 1‖ := by
      by_contra! v
      have a := pow_le_pow_left₀ (mul_nonneg e (norm_nonneg (x 0))) (le_of_not_ge y) 2
      have b := pow_le_pow_left₀ (mul_nonneg e (norm_nonneg (x 1))) v.le 2
      apply h
      simp only [energy,total,kinetic,Fin.sum_univ_two,mul_add,← mul_pow]
      linarith only [a,b]
    exact (mul_le_mul_of_nonneg_left (away _ y') (n _)).trans (le_add_of_nonneg_left j)
  linarith only [mul_le_mul_of_nonneg_left b p.le,
    mul_le_mul_of_nonneg_left (w (ε^2 * energy x)) l]

theorem tail_test (e : 0 ≤ ε) (i : Integrable f) (j : Integrable g)
    (n : ∀ v, 0 ≤ f v) (z : ∀ v, 0 ≤ g v)
    (away : ∀ v, 2 ≤ ε * ‖v‖ → f v ≤ g v)
    (p : 0 < D) (w : ∀ r, 4 - D ≤ weight r)
    (b : D * (∫ v, g v) ≤ ∫ v, f v) :
    ε^2 * (∫ v, f v)^2 ≤ ∫ x, prod f x * integrand (test ε) x := by
  obtain ⟨C,a⟩ := (integrand_support (test ε)).exists_bound_of_continuous
    (integrand_cont (test ε))
  have l := (pair_int i i).const_mul 4
  have r := (pair_int j i).fun_add (pair_int i j)
  have F : Integrable (fun x => 4 * pair f f x - D * (pair g f x + pair f g x)) :=
    l.sub (r.const_mul D)
  refine le_trans ?_ (integral_mono (F.const_mul (ε^2))
    ((raw_prod_int i).mul_bdd (integrand_cont _).aestronglyMeasurable (ae_of_all _ a))
    (fun x => ?_))
  · rw [integral_const_mul,integral_sub l (r.const_mul D),integral_const_mul,integral_const_mul,
      integral_add (pair_int j i) (pair_int i j),pair_mass,pair_mass,pair_mass]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right b (integral_nonneg (μ := volume) n),sq_nonneg (∫ v, f v)]
  rw [test_integrand,mul_left_comm (prod f x)]
  exact mul_le_mul_of_nonneg_left (core_test e n z away p w x) (sq_nonneg _)

end KacLandau.Appendix.Printed
end

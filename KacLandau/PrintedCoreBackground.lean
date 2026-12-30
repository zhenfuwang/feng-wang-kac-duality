import KacLandau.PrintedCoreTrace
import KacLandau.PrintedCorePacket
import KacLandau.PrintedTailBasic

/-! # Removing the two small background contributions on the test support -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

open Hard

variable {R T : PDF Velocity} {ε C : ℝ}

private def Y (T : PDF Velocity) (ε : ℝ) (v : Velocity) := ε^4 * T v + 1

private def G (R T : PDF Velocity) (ε : ℝ) (x : Config 2) :=
  main R ε (x 0) * Y T ε (x 1) + main R ε (x 1) * Y T ε (x 0) + ε^4 * Y T ε (x 0) * Y T ε (x 1)

private theorem G_bound (r : ∀ x, R x ≤ C) (t : ∀ x, T x ≤ C) (h : ε ∈ Ioc (0:ℝ) 1)
    (x : Config 2) : G R T ε x ∈ Icc 0 (3 * (C+1)^2) := by
  have b := pow_le_one₀ h.1.le h.2 (n := 4)
  have a := pow_le_one₀ h.1.le h.2 (n := 8)
  have v (w) : Y T ε w ∈ Icc 0 (C+1) := by
    have n := T.nonneg w
    exact ⟨add_nonneg (mul_nonneg (by positivity) n) zero_le_one,
      add_le_add_left ((mul_le_of_le_one_left n b).trans (t w)) _⟩
  have u (w) : main R ε w ∈ Icc 0 (C+1) :=
    ⟨mul_nonneg (sub_nonneg.mpr a) (R.nonneg _),
      (mul_le_of_le_one_left (R.nonneg w) (sub_le_self _ (by positivity))).trans
        ((r w).trans (le_add_of_nonneg_right zero_le_one))⟩
  have c : 0 ≤ C+1 := (v 0).1.trans (v 0).2
  have q (y z) := mul_le_mul (u y).2 (v z).2 (v z).1 c
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (u _).1 (v _).1) (mul_nonneg (u _).1 (v _).1))
      (mul_nonneg (mul_nonneg (by positivity) (v _).1) (v _).1)
  have l := mul_le_mul ((mul_le_of_le_one_left (v (x 0)).1 b).trans (v (x 0)).2)
    (v (x 1)).2 (v (x 1)).1 c
  unfold G
  linarith only [q (x 0) (x 1),q (x 1) (x 0),l]

private theorem core_V (b : ℝ) (h : ε ∈ Ioc (0:ℝ) (1/2)) {v : Velocity}
    (a : ‖v‖^2 ≤ 3) : V b ε v = 1 := by
  have l : ‖v‖ ≤ 2 := by nlinarith
  have q := mul_le_mul (pow_le_pow_left₀ h.1.le h.2 2) l (norm_nonneg v) (sq_nonneg _)
  rw [V,step_zero _ _ (q.trans (by norm_num))]
  ring

private theorem expansion (b h : ℝ) (e : ε ∈ Ioc (0:ℝ) (1/2)) (x : Config 2) :
    prod (full b ε (main R ε) (correction T ε)) x * inside cutoff h x =
      (1-ε^8)^2 * (prod R.val x * inside cutoff h x) +
      ε^4 * (G R T ε x * inside cutoff h x) := by
  by_cases m : energy x ≤ 3
  · have a : ‖x 0‖^2 + ‖x 1‖^2 ≤ 3 := by
      simpa only [energy,total,kinetic,Fin.sum_univ_two] using m
    have u := core_V b e (v := x 0) (by linarith [sq_nonneg ‖x 1‖])
    have v := core_V b e (v := x 1) (by linarith [sq_nonneg ‖x 0‖])
    simp only [prod,full,G,Y,main,correction,u,v]
    ring
  have z : cutoff (energy x) = 0 := (shellBump 1).zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    norm_num [shellBump]
    exact le_of_not_ge m)
  simp [inside,quad,z]

theorem background_bound (d : Continuous R.val) (k : Continuous T.val)
    (r : ∀ x, R x ≤ C) (t : ∀ x, T x ≤ C) {D : ℝ}
    (j : Budget (3 * (C+1)^2) D (inside cutoff))
    (b : ℝ) {h : ℝ} (v : h ∈ Ioc (0:ℝ) (1/8)) (e : ε ∈ Ioc (0:ℝ) (1/2)) :
    (1-ε^8)^2 * (∫ x, prod R.val x * inside cutoff h x) - ε^4 * D ≤
      ∫ x, prod (full b ε (main R ε) (correction T ε)) x * inside cutoff h x := by
  have c : Continuous (G R T ε) := by unfold G main Y; fun_prop
  have i : Continuous (inside cutoff h) := (quad_smooth cutoff_diff (inner_smooth _)).continuous
  have a : HasCompactSupport (inside cutoff h) := quad_compact cutoff_supp _
  have l : Integrable (fun x => prod R.val x * inside cutoff h x) := ((cont_prod d).mul i).integrable_of_hasCompactSupport (μ := volume) a.mul_left
  have o : Integrable (fun x => G R T ε x * inside cutoff h x) := (c.mul i).integrable_of_hasCompactSupport (μ := volume) a.mul_left
  have u := (abs_le.mp (j h v _ (G_bound r t ⟨e.1,e.2.trans (by norm_num)⟩)).1).1
  simp_rw [expansion b h e]
  rw [integral_add (l.const_mul _) (o.const_mul _),integral_const_mul,integral_const_mul,
    sub_eq_add_neg,← mul_neg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left u (by positivity)) _

end KacLandau.Appendix.Printed.Core
end

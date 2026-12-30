import KacLandau.JointFullDirection

/-! # Dissipation of the Fisher density by the Cartesian heat operator -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


open Barrier

def fisher (f : Config n → ℝ) := variation (potential f) f

theorem fisher_eq {P : PDF (Config n)} (d : ContDiff ℝ 3 P.val) (p : ∀ x, 0 < P x) :
    fisher P.val = density P := by
  funext x
  unfold fisher variation density form
  rw [mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold derivative dir
  rw [log_derivative d p]
  have y := p x
  field_simp
  ring

theorem var_two (d : ContDiff ℝ 3 f) (e : ContDiff ℝ 3 g) :
    ContDiff ℝ 2 (variation f g) := by
  have a := d.fderiv_right (m := 2) (by norm_num)
  have b := e.fderiv_right (m := 2) (by norm_num)
  exact (contDiff_const.mul (ContDiff.sum fun _ _ =>
    (a.clm_apply contDiff_const).mul (b.clm_apply contDiff_const))).sub
      ((ContDiff.sum fun _ _ => (a.clm_apply contDiff_const).mul
        (a.clm_apply contDiff_const)).mul (e.of_le (by decide)))

theorem fisher_diff (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) : ContDiff ℝ 2 (fisher f) :=
  var_two (log_diff d p) d

theorem dir_fisher (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (u : Config n) :
    dir u (fisher f) = variation (potential f) (dir u f) := by
  funext x
  rw [fisher,dir_variation u ((log_diff d p).of_le (by decide)).contDiffAt
    (d.of_le (by decide)).contDiffAt]
  have e : form (dir u (potential f)) f x =
      form (dir u (potential f)) (potential f) x * f x := by
    unfold form
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    unfold dir
    rw [log_derivative d p]; ring
  rw [e,sub_self,mul_zero,add_zero]

theorem dir_two (d : ContDiff ℝ 3 f) (u : Config n) : ContDiff ℝ 2 (dir u f) :=
  (d.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

theorem second_heat (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (u x : Config n) :
    variation (potential f) (dir u (dir u f)) x ≤ dir u (dir u (fisher f)) x := by
  have l := log_diff d p
  have k : dir u f = fun y => f y * dir u (potential f) y := funext fun y => log_derivative d p y u
  have m := score_factor d p (one (dir_two l u)) (dir u (potential f)) x
  rw [← k,← congrFun k x] at m
  rw [dir_fisher d p,dir_variation u (l.of_le (by decide)).contDiffAt
    (dir_two d u).contDiffAt,m]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (mul_nonneg (p x).le (sum_nonneg fun _ _ => mul_self_nonneg _)))

theorem lap_repr (d : ContDiff ℝ 2 f) :
    laplacian f = fun x => ∑ i, dir (unit i) (dir (unit i) f) x := by
  funext x
  rw [Fintype.sum_prod_type]
  simp only [dir_dir _ _ _ d]
  rfl

theorem lap_diff (d : ContDiff ℝ 3 f) : ContDiff ℝ 1 (laplacian f) := by
  rw [lap_repr (d.of_le (by decide))]
  exact ContDiff.sum fun _ _ => dir_d _ (dir_two d _)

theorem heat_le (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (x : Config n) :
    variation (potential f) (laplacian f) x ≤ laplacian (fisher f) x := by
  rw [lap_repr (d.of_le (by decide)),lap_repr (fisher_diff d p)]
  refine le_trans (le_of_eq (variation_sums (potential f) (A := fun i : Index n => dir (unit i) (dir (unit i) f))
      (fun i => dir_d _ (dir_two d _)) x)) ?_
  exact sum_le_sum fun _ _ => second_heat d p _ x

end KacLandau.JointFisher.Angular.Full
end

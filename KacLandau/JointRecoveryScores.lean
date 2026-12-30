import KacLandau.JointRecoveryExact

/-! # Comparing weak scores in a common Lebesgue space -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open MaxwellMolecules
open scoped RealInnerProductSpace
variable {R Q : PDF (Config n)} {w : Scores R}


def weighted (R : PDF (Config n)) (z : Config n → JointFisher.Vec n) (x : Config n) :=
  root R x • z x

theorem square (R : PDF (Config n)) (z : Config n → JointFisher.Vec n) (x : Config n) :
    ‖weighted R z x‖^2 = R x * ‖z x‖^2 := by
  rw [weighted,root,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (R.nonneg x)]

theorem weighted_mem (R : PDF (Config n)) {z : Config n → JointFisher.Vec n}
    (m : Measurable z) (j : MemLp z 2 R.prob) : MemLp (weighted R z) 2 volume := by
  have a : Measurable (weighted R z) := R.meas.sqrt.smul m
  rw [memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable]
  simp_rw [square]
  exact R.expect_int.mp ((memLp_two_iff_integrable_sq_norm j.1).mp j)

theorem score_mem (w : Scores R) : MemLp (weighted R w) 2 volume :=
  weighted_mem R (Lp.stronglyMeasurable _).measurable (Lp.memLp w)

theorem field_mem (R : PDF (Config n)) (v : Field n) :
    MemLp (weighted R (flatten ∘ v.val)) 2 volume :=
  weighted_mem R (flatten.continuous.comp v.smooth.continuous).measurable (v.mem R)

theorem weighted_gap (w : Scores R) (v : Field n) :
    (∫ x, ‖weighted R w x + weighted R (flatten ∘ v.val) x‖^2) = ‖w + v.image R‖^2 := by
  have e (x : Config n) : weighted R w x + weighted R (flatten ∘ v.val) x =
      weighted R (fun y => w y + flatten (v.val y)) x := (smul_add _ _ _).symm
  simp_rw [e,square]
  rw [← R.expect (fun x => ‖w x + flatten (v.val x)‖^2),← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add w (v.image R),v.image_ae R] with x a b
  simp only [a,Pi.add_apply,b,Function.comp_apply,real_inner_self_eq_norm_sq]

theorem weighted_fisher (h : WeakScore R w) :
    (∫ x, ‖weighted R w x‖^2) = R.jointFisher.toReal := by
  simp_rw [square]
  rw [← R.expect (fun x => ‖w x‖^2),h.eq_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]

theorem gap_limit (h : WeakScore R w)
    {z : ∀ m, Scores (approxLaw R m)} (j : ∀ m, WeakScore (approxLaw R m) (z m))
    (v : Field n) :
    Tendsto (fun m => ‖z m + v.image (approxLaw R m)‖^2) atTop (𝓝 (‖w + v.image R‖^2)) := by
  have a : R.jointFisher ≠ ⊤ := by rw [h.eq]; exact ENNReal.ofReal_ne_top
  have b := ((ENNReal.tendsto_toReal a).comp (exact_recovery R)).sub (objective_limit R v)
  simp only [Function.comp_apply,h.gap,h.eq,fun m => (j m).gap,fun m => (j m).eq,
    ENNReal.toReal_ofReal (sq_nonneg _),sub_sub_cancel] at b
  exact b

theorem field_limit (R : PDF (Config n)) (v : Field n) :
    Tendsto (fun m => ∫ x, ‖weighted (approxLaw R m) (flatten ∘ v.val) x -
      weighted R (flatten ∘ v.val) x‖^2) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := (v.support.comp_left (map_zero flatten)).exists_bound_of_continuous
    (flatten.continuous.comp v.smooth.continuous)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_)
    (by simpa only [zero_mul] using (roots_limit R).mul_const (B^2))
  have q := ((root_mem (approxLaw R m)).sub (root_mem R)).integrable_sq
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (q.mul_const _)
    (ae_of_all _ fun x => ?_)
  simp only [weighted,← sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b x) 2) (sq_nonneg _)

end KacLandau.JointFisher.Recovery
end

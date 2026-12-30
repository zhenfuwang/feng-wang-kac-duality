import KacLandau.JointRecoverySymmetry

/-! # Exact Fisher recovery, including infinite initial information -/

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


theorem objective_limit (R : PDF (Config n)) (v : Field n) :
    Tendsto (fun m => ∫ x, integrand v x ∂(approxLaw R m).prob) atTop
      (𝓝 (∫ x, integrand v x ∂R.prob)) := by
  obtain ⟨A,b⟩ := (integrand_support v).exists_bound_of_continuous (integrand_cont v)
  have i (S : PDF (Config n)) :=
    S.int.mul_bdd (integrand_cont v).aestronglyMeasurable (ae_of_all _ b)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (by
    simpa only [zero_mul] using (law_distance R).mul_const A)
  rw [Real.dist_eq,PDF.expect,PDF.expect,← integral_sub (i _) (i _),lOne,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (((approxLaw R m).int.sub R.int).abs.mul_const A) ?_)
  refine ae_of_all _ fun x => ?_
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (b x)) (abs_nonneg _)

theorem exact_recovery (R : PDF (Config n)) :
    Tendsto (fun m => (approxLaw R m).jointFisher) atTop (𝓝 R.jointFisher) := by
  rw [tendsto_order]
  constructor
  · intro D b
    obtain ⟨v,l⟩ := lt_iSup_iff.mp b
    have i := (ENNReal.continuous_ofReal.tendsto _).comp (objective_limit R v)
    filter_upwards [i.eventually (lt_mem_nhds l)] with m j
    exact j.trans_le (le_iSup (fun y : Field n =>
      ENNReal.ofReal (∫ x, integrand y x ∂(approxLaw R m).prob)) v)
  intro D b
  obtain ⟨C,d,e⟩ := exists_between b
  exact (upper_approximation R C d).mono fun _ l => l.trans_lt e

theorem finite_approximation (h : R.jointFisher ≠ ⊤) (m : ℕ) :
    (approxLaw R m).jointFisher ≠ ⊤ := by
  obtain ⟨C,b⟩ := gradient_bound n
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fisher_bound h b m)

def root (R : PDF (Config n)) (x : Config n) := √(R x)

theorem root_mem (R : PDF (Config n)) : MemLp (root R) 2 volume :=
  (memLp_two_iff_integrable_sq R.meas.sqrt.aestronglyMeasurable).mpr
    (R.int.congr (ae_of_all _ fun x => (Real.sq_sqrt (R.nonneg x)).symm))

theorem root_bound (Q R : PDF (Config n)) (x) : (root Q x - root R x)^2 ≤ |Q x - R x| := by
  have q : root Q x ^ 2 = Q x := Real.sq_sqrt (Q.nonneg x)
  have r : root R x ^ 2 = R x := Real.sq_sqrt (R.nonneg x)
  rcases le_total (Q x) (R x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have a : root Q x ≤ root R x := Real.sqrt_le_sqrt h
    nlinarith [mul_nonneg (show 0 ≤ root Q x from Real.sqrt_nonneg _) (sub_nonneg.mpr a)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have a : root R x ≤ root Q x := Real.sqrt_le_sqrt h
  nlinarith [mul_nonneg (show 0 ≤ root R x from Real.sqrt_nonneg _) (sub_nonneg.mpr a)]

theorem roots_limit (R : PDF (Config n)) :
    Tendsto (fun m => ∫ x, (root (approxLaw R m) x - root R x)^2) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_)
    (law_distance R)
  exact integral_mono ((root_mem _).sub (root_mem _)).integrable_sq
    ((approxLaw R m).int.sub R.int).abs (root_bound _ _)

end KacLandau.JointFisher.Recovery
end
